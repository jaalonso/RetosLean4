-- Reto_46.lean
-- El factorial con acumulador es equivalente al recursivo.
-- Sevilla, 4 de enero de 2027
-- ---------------------------------------------------------------

-- ---------------------------------------------------------------
-- La definición recursiva del factorial en Lean 4 es
--    def factR : Nat → Nat
--      | 0 => 1
--      | n + 1 => (n + 1) * factR n
--
-- La definición recursiva puede transformarse en una iterativa
-- mediante un acumulador como sigue
--    def factI' : Nat → Nat → Nat
--      | 0, x => x
--      | n + 1, x => factI' n ((n + 1) * x)
--
--    def factI (n : Nat) : Nat :=
--      factI' n 1
--
-- Demostrar que ambas definiciones son equivalentes; es decir,
-- que para todo n ∈ ℕ,
--    factI n = factR n
-- ---------------------------------------------------------------

-- Demostración en lenguaje natural
-- ================================

-- Se demuestra a partir de un lema auxiliar que afirma que
--    ∀ n, ∀ x, factI' n x = x * factR n
-- En efecto, sea n ∈ ℕ, entonces
--    factI n = factI' n 1   [por def. de factI]
--            = 1 * factR n  [por el lema con x = 1]
--            = factR n      [por álgebra]
--
-- El lema se demuestra por inducción sobre n.
--
-- Base de la inducción: Hay que demostrar que
--    ∀ x, factI' 0 x = x * factR 0
-- Sea x ∈ ℕ, entonces
--    factI' 0 x = x            [por def. de factI']
--               = x * 1        [por álgebra]
--               = x * factR 0  [por def. de factR]
--
-- Paso de inducción: Supongamos que se cumple para m; es decir,
-- se tiene la hipótesis de inducción
--    ∀ x, factI' m x = x * factR m                           (HI)
-- y se tiene que demostrar que
--    ∀ x, factI' (m + 1) x = x * factR (m + 1)
-- Para ello, sea x ∈ ℕ. Entonces,
--    factI' (m + 1) x
--    = factI' m ((m + 1) * x)   [por def. de factI']
--    = ((m + 1) * x) * factR m  [por HI]
--    = x * ((m + 1) * factR m)  [por álgebra]
--    = x * factR (m + 1)        [por def. de factR]

-- Demostraciones en Lean 4
-- ========================

import Mathlib.Tactic

def factR : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factR n

def factI' : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => factI' n ((n + 1) * x)

def factI (n : Nat) : Nat :=
  factI' n 1

-- 1ª demostración del lema
-- ========================

example
  (n x : Nat)
  : factI' n x = x * factR n :=
by
  induction n generalizing x with
  | zero =>
    -- x : ℕ
    -- ⊢ factI' 0 x = x * factR 0
    grind [factI', factR]
  | succ m HI =>
    -- m : ℕ
    -- HI : ∀ (x : ℕ), factI' m x = x * factR m
    -- x : ℕ
    -- ⊢ factI' (m + 1) x = x * factR (m + 1)
    grind [factI', factR]

-- 2ª demostración del lema
-- ========================

example
  (n x : Nat)
  : factI' n x = x * factR n :=
by
  induction n generalizing x <;> grind [factI', factR]

-- 3ª demostración del lema
-- ========================

example
  (n x : Nat)
  : factI' n x = x * factR n :=
by
  induction n generalizing x with
  | zero =>
    -- x : ℕ
    -- ⊢ factI' 0 x = x * factR 0
    simp [factI', factR]
  | succ m HI =>
    -- m : ℕ
    -- HI : ∀ (x : ℕ), factI' m x = x * factR m
    -- x : ℕ
    -- ⊢ factI' (m + 1) x = x * factR (m + 1)
    calc factI' (m + 1) x
         = factI' m ((m + 1) * x)   := rfl
       _ = ((m + 1) * x) * factR m  := HI ((m + 1) * x)
       _ = x * ((m + 1) * factR m)  := by ring
       _ = x * factR (m + 1)        := rfl

-- 4ª demostración del lema
-- ========================

lemma aux
  (n x : Nat)
  : factI' n x = x * factR n :=
by
  induction n generalizing x with
  | zero =>
    -- x : ℕ
    -- ⊢ factI' 0 x = x * factR 0
    calc factI' 0 x
         = x           := rfl
       _ = x * factR 0 := (mul_one x).symm
  | succ m HI =>
    -- m : ℕ
    -- HI : ∀ (x : ℕ), factI' m x = x * factR m
    -- x : ℕ
    -- ⊢ factI' (m + 1) x = x * factR (m + 1)
    calc factI' (m + 1) x
         = factI' m ((m + 1) * x)   := rfl
       _ = ((m + 1) * x) * factR m  := HI ((m + 1) * x)
       _ = (x * (m + 1)) * factR m  := congrArg (· * factR m) (mul_comm (m + 1) x)
       _ = x * ((m + 1) * factR m)  := mul_assoc x (m + 1) (factR m)
       _ = x * factR (m + 1)        := rfl

-- 1ª demostración de la equivalencia
-- ==================================

example
  (n : Nat)
  : factI n = factR n :=
by
  simp [factI, aux]

-- 2ª demostración de la equivalencia
-- ==================================

example
  (n : Nat)
  : factI n = factR n :=
by
  calc factI n
       = factI' n 1   := rfl
     _ = 1 * factR n  := aux n 1
     _ = factR n      := one_mul (factR n)
