#!/usr/bin/env python3
"""Genera las soluciones autocontenidas de Lean4Web a partir de RetosLean4.

Uso desde la raíz del repositorio:

    python3 scripts/generar_lean4web.py
    python3 scripts/generar_lean4web.py --only 39
    python3 scripts/generar_lean4web.py --only Reto_39 --stdout
    python3 scripts/generar_lean4web.py --check

Solo expande importaciones de RetosLean4.*. Las importaciones de Mathlib se
conservan y se elimina la línea `module`. Se copian las declaraciones usadas,
no módulos completos, y después deben comprobarse los resultados con Lean.

Limitación deliberada: los módulos con namespace no se expanden; el generador
se detiene en vez de arriesgarse a producir código incorrecto. Las section se
tratan como envoltorios transparentes.
No modifica Lean4Web/Enunciado/.
"""

from __future__ import annotations

import argparse
import re
import sys
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable


MODIFIERS = (
    "public", "private", "protected", "noncomputable", "partial", "unsafe",
    "scoped", "local",
)
MOD = rf"(?:(?:{'|'.join(MODIFIERS)})\s+)*"
ATTR = r"(?:@\[[^\n]*\]\s*)?"
COMMANDS = (
    "module", "import", "theorem", "lemma", "def", "abbrev", "instance",
    "opaque", "axiom", "inductive", "structure", "class", "example",
    "variable", "open", "set_option", "universe", "universes",
    "namespace", "section", "end", "notation", "infix", "infixl",
    "infixr", "prefix", "postfix", "syntax", "macro_rules", "macro",
    "elab", "#check", "#print", "#eval", "#guard", "#example",
)
COMMAND_RE = re.compile(rf"^{ATTR}{MOD}(?:{'|'.join(COMMANDS)})(?=\s|$)")
DECL_RE = re.compile(
    rf"^{ATTR}{MOD}"
    r"(?P<kind>theorem|lemma|def|abbrev|instance|opaque|axiom|inductive|structure|class)"
    r"\s+(?P<name>[^\s(\[{:]+)"
)
IMPORT_RE = re.compile(
    r"^(?:public\s+)?import\s+(?P<module>[A-Za-z_][\w.]*)\s*(?:--.*)?$"
)
SUPPORT_KINDS = {"open", "set_option", "universe", "universes"}
TARGET_SUPPORT_KINDS = SUPPORT_KINDS | {"variable"}


class GenerationError(Exception):
    """Una construcción no se puede expandir de forma segura."""


@dataclass
class Block:
    kind: str
    text: str
    start: int
    name: str | None = None


@dataclass
class Module:
    name: str
    path: Path
    text: str
    blocks: list[Block]
    imports: list[str] = field(default_factory=list)
    declarations: dict[str, Block] = field(default_factory=dict)


class Generator:
    def __init__(self, root: Path, source_dir: str, output_dir: str):
        self.root = root
        self.source_dir = source_dir
        self.output_dir = output_dir
        self.source_package = source_dir.rstrip("/").split("/")[-1]
        self.modules: dict[str, Module] = {}

    def module_path(self, name: str) -> Path:
        return self.root / Path(*name.split(".")).with_suffix(".lean")

    def load_module(self, name: str) -> Module:
        if name in self.modules:
            return self.modules[name]
        path = self.module_path(name)
        try:
            text = path.read_text(encoding="utf-8")
        except OSError as exc:
            raise GenerationError(f"No puedo leer {path}: {exc}") from exc
        module = Module(name, path, text, self.parse_blocks(text))
        # Regístrelo antes de seguir los imports para poder diagnosticar ciclos.
        self.modules[name] = module
        for block in module.blocks:
            if block.kind == "import":
                match = IMPORT_RE.match(block.text.splitlines()[0])
                if match:
                    module.imports.append(match.group("module"))
            elif block.name:
                if block.name in module.declarations:
                    raise GenerationError(
                        f"{path}: declaración repetida: {block.name}"
                    )
                module.declarations[block.name] = block
        return module

    @staticmethod
    def parse_blocks(text: str) -> list[Block]:
        lines = text.splitlines(keepends=True)
        starts = [i for i, line in enumerate(lines) if COMMAND_RE.match(line)]
        blocks: list[Block] = []
        for pos, start in enumerate(starts):
            end = starts[pos + 1] if pos + 1 < len(starts) else len(lines)
            raw = "".join(lines[start:end])
            first = lines[start]
            match = DECL_RE.match(first)
            if match:
                blocks.append(Block(
                    match.group("kind"), raw, start, match.group("name")
                ))
                continue
            first = re.sub(rf"^{ATTR}{MOD}", "", first)
            kind = first.split(None, 1)[0].strip()
            blocks.append(Block(kind, raw, start))
        return blocks

    def local_imports(self, module: Module) -> list[str]:
        prefix = self.source_package + "."
        return [name for name in module.imports if name.startswith(prefix)]

    def external_imports(self, module: Module) -> list[str]:
        result = []
        for block in module.blocks:
            if block.kind != "import":
                continue
            match = IMPORT_RE.match(block.text.splitlines()[0])
            if match:
                name = match.group("module")
                if not name.startswith(self.source_package + "."):
                    result.append(f"import {name}\n")
        # Las importaciones repetidas no aportan nada al archivo generado.
        return list(dict.fromkeys(result))

    def import_order(self, target: Module) -> list[str]:
        """Dependencias antes que dependientes; detecta ciclos locales."""
        ordered: list[str] = []
        visiting: list[str] = []
        visited: set[str] = set()

        def visit(name: str) -> None:
            if name in visited:
                return
            if name in visiting:
                cycle = " -> ".join(visiting[visiting.index(name):] + [name])
                raise GenerationError(f"Ciclo de importaciones: {cycle}")
            visiting.append(name)
            module = self.load_module(name)
            for dependency in self.local_imports(module):
                visit(dependency)
            visiting.pop()
            visited.add(name)
            if name != target.name:
                ordered.append(name)

        for dependency in self.local_imports(target):
            visit(dependency)
        return ordered

    @staticmethod
    def code_only(text: str) -> str:
        """Quita comentarios y cadenas para no tomar dependencias falsas."""
        out: list[str] = []
        i = 0
        depth = 0
        in_string = False
        while i < len(text):
            pair = text[i:i + 2]
            if depth:
                if pair == "/-":
                    depth += 1
                    i += 2
                elif pair == "-/":
                    depth -= 1
                    i += 2
                else:
                    if text[i] == "\n":
                        out.append("\n")
                    i += 1
                continue
            if in_string:
                if text[i] == "\\" and i + 1 < len(text):
                    i += 2
                elif text[i] == '"':
                    in_string = False
                    i += 1
                else:
                    i += 1
                continue
            if pair == "--":
                end = text.find("\n", i)
                if end == -1:
                    break
                out.append("\n")
                i = end + 1
            elif pair == "/-":
                depth = 1
                i += 2
            elif text[i] == '"':
                in_string = True
                i += 1
            else:
                out.append(text[i])
                i += 1
        return "".join(out)

    @staticmethod
    def mentions(text: str, names: Iterable[str]) -> list[str]:
        code = Generator.code_only(text)
        found = []
        for name in names:
            # También admite una referencia cualificada: Prefijo.nombre.
            if re.search(rf"(?<![\w]){re.escape(name)}(?![\w])", code):
                found.append(name)
        return found

    @staticmethod
    def variable_names(text: str) -> list[str]:
        """Nombres declarados en un comando variable (ligaduras tipadas)."""
        first_line = Generator.code_only(text).strip()
        return re.findall(r"[({\[]\s*([^\W\d][\w']*)\s*:", first_line)

    @staticmethod
    def declaration_header(text: str) -> str:
        code = Generator.code_only(text)
        match = re.search(r"^\s*:=|:=", code, re.MULTILINE)
        return code[:match.start()] if match else code

    def required_variables(self, module: Module, selected: set[str]) -> list[str]:
        declarations = [module.declarations[name] for name in selected]
        result = []
        for block in module.blocks:
            if block.kind != "variable":
                continue
            for name in self.variable_names(block.text):
                needed = False
                for declaration in declarations:
                    code = self.code_only(declaration.text)
                    header = self.declaration_header(declaration.text)
                    explicit = re.search(
                        rf"[({{\[]\s*{re.escape(name)}\s*:", header
                    )
                    if re.search(rf"(?<![\w]){re.escape(name)}(?![\w])", code) \
                            and not explicit:
                        needed = True
                        break
                if needed:
                    result.append(block.text)
                    break
        return result

    @staticmethod
    def unsupported_namespaces(module: Module, selected: set[str]) -> None:
        if not selected:
            return
        for block in module.blocks:
            if block.kind == "namespace":
                raise GenerationError(
                    f"{module.path}: usa namespace; esta versión todavía no "
                    "expande nombres dentro de espacios de nombres."
                )

    @staticmethod
    def normalize_public(text: str) -> str:
        # Los archivos Lean4Web no usan el sistema de módulos de Lean 4.37.
        return re.sub(
            r"^public\s+(?=(?:(?:private|protected|noncomputable|partial|unsafe|"
            r"scoped|local)\s+)*(?:theorem|lemma|def|abbrev|instance|opaque|"
            r"axiom|inductive|structure|class)\b)",
            "",
            text,
            flags=re.MULTILINE,
        )

    def find_dependencies(
        self, target: Module, order: list[str]
    ) -> dict[str, set[str]]:
        candidates: dict[str, list[tuple[str, Block]]] = defaultdict(list)
        for module_name in order:
            module = self.load_module(module_name)
            for name, block in module.declarations.items():
                candidates[name].append((module_name, block))

        target_text = "".join(
            block.text for block in target.blocks
            if block.kind not in {"module", "import"}
        )
        pending = self.mentions(target_text, candidates)
        selected: dict[str, set[str]] = defaultdict(set)
        seen: set[str] = set()

        while pending:
            name = pending.pop(0)
            if name in seen:
                continue
            seen.add(name)
            definitions = candidates[name]
            if len(definitions) != 1:
                where = ", ".join(module for module, _ in definitions)
                raise GenerationError(
                    f"{target.path}: {name} está definido en varios módulos "
                    f"({where}); no puedo elegir una copia sin ambigüedad."
                )
            module_name, block = definitions[0]
            selected[module_name].add(name)
            for dependency in self.mentions(block.text, candidates):
                if dependency not in seen:
                    pending.append(dependency)
        return selected

    @staticmethod
    def provenance(module_name: str, count: int) -> str:
        match = re.fullmatch(r".*Reto_(\d+)", module_name)
        if match:
            singular = count == 1
            title = f"-- {'Lema' if singular else 'Lemas'} del reto {match.group(1)}"
        else:
            title = f"-- Declaraciones de {module_name}"
        return title + "\n-- " + "=" * (len(title) - 3) + "\n\n"

    def dependency_text(
        self, module_name: str, names: set[str], provenance: bool = True
    ) -> str:
        module = self.load_module(module_name)
        self.unsupported_namespaces(module, names)
        ordered_names = [
            block.name for block in module.blocks
            if block.name in names
        ]
        pieces: list[str] = []
        # open/universe/set_option pueden ser necesarios para interpretar
        # las declaraciones copiadas. Se deduplican conservando su orden.
        for block in module.blocks:
            if block.kind in SUPPORT_KINDS:
                pieces.append(self.split_trailing_comment(block.text)[0].strip("\n"))
        for variable in self.required_variables(module, names):
            pieces.append(self.split_trailing_comment(variable)[0].strip("\n"))
        for name in ordered_names:
            if name:
                declaration = self.split_trailing_comment(
                    module.declarations[name].text
                )[0]
                pieces.append(self.normalize_public(declaration).strip("\n"))
        text = "\n\n".join(pieces)
        if provenance and module_name != self.source_package + ".Defs":
            text = self.provenance(module_name, len(ordered_names)) + text
        return text

    @staticmethod
    def split_trailing_comment(text: str) -> tuple[str, str]:
        """Separa comentarios de sección situados tras un comando."""
        lines = text.splitlines(keepends=True)
        for i, line in enumerate(lines[1:], start=1):
            if line.startswith("--") or line.startswith("/-") or line.startswith("/--"):
                return "".join(lines[:i]), "".join(lines[i:])
        return text, ""

    def target_parts(self, target: Module) -> tuple[str, list[str], str]:
        for block in target.blocks:
            if block.kind == "namespace":
                raise GenerationError(
                    f"{target.path}: namespace todavía no está soportado."
                )
        support = [
            self.split_trailing_comment(block.text)[0].strip("\n")
            for block in target.blocks
            if block.kind in TARGET_SUPPORT_KINDS
        ]
        body_pieces = []
        for block in target.blocks:
            if block.kind in {"module", "import"}:
                continue
            if block.kind in TARGET_SUPPORT_KINDS:
                body_pieces.append(self.split_trailing_comment(block.text)[1])
            else:
                body_pieces.append(block.text)
        return self.external_imports(target), support, self.normalize_public(
            "".join(body_pieces)
        )

    def generate(self, target: Module) -> str:
        order = self.import_order(target)
        selected = self.find_dependencies(target, order)
        imports, support, body = self.target_parts(target)

        # Todo lo anterior a `module` son los comentarios del enunciado.
        first_command = target.blocks[0].start if target.blocks else 0
        header = "".join(target.text.splitlines(keepends=True)[:first_command])
        header = header.rstrip("\n")

        defs_name = self.source_package + ".Defs"
        defs = ""
        if selected.get(defs_name):
            defs = self.dependency_text(
                defs_name, selected[defs_name], provenance=False
            )

        dependencies = []
        for module_name in order:
            if module_name == defs_name or not selected.get(module_name):
                continue
            dependencies.append(
                self.dependency_text(module_name, selected[module_name])
            )

        commands = "\n\n".join(
            command.strip("\n") for command in imports
        )

        parts = [header]
        if commands:
            parts.append(commands)
        if defs:
            parts.append(defs.strip("\n"))
        if support:
            parts.append("\n".join(dict.fromkeys(support)).strip("\n"))
        parts.extend(piece.strip("\n") for piece in dependencies)
        parts.append(body.strip("\n"))
        return "\n\n".join(part for part in parts if part) + "\n"


def select_targets(root: Path, source_dir: str, only: list[str]) -> list[Path]:
    directory = root / source_dir
    files = list(directory.glob("Reto_*.lean"))
    if only:
        wanted = set()
        for item in only:
            name = Path(item).stem
            if name.isdigit():
                name = f"Reto_{name}"
            wanted.add(name)
        files = [path for path in files if path.stem in wanted]
        missing = wanted - {path.stem for path in files}
        if missing:
            raise GenerationError(f"No encuentro: {', '.join(sorted(missing))}")
    def number(path: Path) -> tuple[int, str]:
        match = re.search(r"(\d+)", path.stem)
        return (int(match.group(1)) if match else 10**9, path.name)
    return sorted(files, key=number)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root", type=Path, default=Path(__file__).resolve().parents[1],
        help="raíz del repositorio (por defecto, el padre de scripts/)",
    )
    parser.add_argument("--source", default="RetosLean4", help="directorio fuente")
    parser.add_argument("--output", default="Lean4Web", help="directorio generado")
    parser.add_argument("--only", action="append", default=[],
                        help="solo un reto: 39, Reto_39 o Reto_39.lean; repetible")
    parser.add_argument("--check", action="store_true",
                        help="no escribe: falla si los archivos no están al día")
    parser.add_argument("--stdout", action="store_true",
                        help="imprime un único archivo generado y no escribe nada")
    args = parser.parse_args()

    try:
        root = args.root.resolve()
        targets = select_targets(root, args.source, args.only)
        if not targets:
            raise GenerationError("No hay archivos Reto_*.lean que procesar.")
        if args.stdout and len(targets) != 1:
            raise GenerationError("--stdout requiere --only con un único reto.")

        generator = Generator(root, args.source, args.output)
        failures: list[str] = []
        for path in targets:
            name = path.relative_to(root).with_suffix("").as_posix().replace("/", ".")
            target = generator.load_module(name)
            generated = generator.generate(target)
            if args.stdout:
                sys.stdout.write(generated)
                continue
            destination = root / args.output / path.name
            if args.check:
                if not destination.exists() or destination.read_text(encoding="utf-8") != generated:
                    failures.append(str(destination.relative_to(root)))
                    print(f"DESACTUALIZADO: {destination.relative_to(root)}")
                else:
                    print(f"AL DÍA:       {destination.relative_to(root)}")
            else:
                destination.parent.mkdir(parents=True, exist_ok=True)
                temporary = destination.with_suffix(".lean.tmp")
                temporary.write_text(generated, encoding="utf-8")
                temporary.replace(destination)
                print(f"GENERADO:     {destination.relative_to(root)}")

        if failures:
            print(
                "\nArchivos desactualizados: "
                + ", ".join(failures)
                + "\nEjecuta scripts/generar_lean4web.py y después comprueba con Lean.",
                file=sys.stderr,
            )
            return 1
        return 0
    except GenerationError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
