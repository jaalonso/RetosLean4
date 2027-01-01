-- Reto_47.lean
-- Concatenación de coge y elimina.
-- Sevilla, 6 de enero de 2027
-- ---------------------------------------------------------------

-- ---------------------------------------------------------------
-- En Lean 4 se definen las funciones conc, coge y elimina tales
-- que
-- + (conc xs ys) es la lista obtenida concatenando las listas xs
--   e ys.
-- + (coge n xs) es la lista formada por los primeros n elementos
--   de la lista xs y
-- + (elimina n xs) es la lista obtenida eliminando los n primeros
--   elementos de xs.
-- Sus definiciones son
--    def conc {α : Type} : List α → List α → List α
--      | [], ys => ys
--      | x :: xs, ys => x :: conc xs ys
--
--    def coge {α : Type} : Nat → List α → List α
--      | 0, _ => []
--      | _, [] => []
--      | n + 1, x :: xs => x :: coge n xs
--
--    def elimina {α : Type} : Nat → List α → List α
--      | 0, xs => xs
--      | _, [] => []
--      | n + 1, _ :: xs => elimina n xs
--
-- Demostrar que, para todo n ∈ ℕ y toda lista xs, se tiene que
--    conc (coge n xs) (elimina n xs) = xs
-- ---------------------------------------------------------------

-- Demostración en lenguaje natural
-- ================================

-- Se demuestra por inducción sobre n que
--    ∀ xs, conc (coge n xs) (elimina n xs) = xs
--
-- Caso base. Tenemos que demostrar que, para toda lista xs, se
-- tiene
--    conc (coge 0 xs) (elimina 0 xs) = xs
-- En efecto,
--    conc (coge 0 xs) (elimina 0 xs)
--    = conc [] xs                       [por def. de coge y elimina]
--    = xs                               [por def. de conc]
--
-- Paso inductivo. Supongamos que para m se cumple la hipótesis de
-- inducción (HI):
--    ∀ xs, conc (coge m xs) (elimina m xs) = xs
-- Tenemos que demostrar que
--    ∀ xs, conc (coge (m + 1) xs) (elimina (m + 1) xs) = xs
-- Sea xs una lista cualquiera. Lo demostraremos por casos sobre
-- xs.
--
-- Caso 1: Supongamos que xs es la lista vacía. Entonces,
--    conc (coge (m + 1) xs)
--         (elimina (m + 1) xs)
--    = conc (coge (m + 1) [])
--           (elimina (m + 1) [])        [por hipótesis del caso]
--    = conc [] []                       [por def. de coge y elimina]
--    = []                               [por def. de conc]
--    = xs                               [por hipótesis del caso]
--
-- Caso 2: Supongamos que xs no es la lista vacía. Entonces,
-- existen y e ys tales que
--    xs = y :: ys
-- Por tanto,
--    conc (coge (m + 1) xs)
--         (elimina (m + 1) xs)
--    = conc (coge (m + 1) (y :: ys))
--           (elimina (m + 1) (y :: ys)) [por hipótesis del caso]
--    = conc (y :: coge m ys)
--           (elimina m ys)              [por def. de coge y elimina]
--    = y :: conc (coge m ys)
--                (elimina m ys)         [por def. de conc]
--    = y :: ys                          [por HI]
--    = xs                               [por hipótesis del caso]

-- Demostraciones en Lean 4
-- ========================

import Mathlib.Tactic

def conc {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: conc xs ys

def coge {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => x :: coge n xs

def elimina {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _, [] => []
  | n + 1, _ :: xs => elimina n xs

variable {α : Type}
variable (n : Nat)
variable (xs : List α)

-- 1ª demostración
-- ===============

example : conc (coge n xs) (elimina n xs) = xs :=
by
  induction n generalizing xs with
  | zero =>
    -- ⊢ conc (coge 0 xs) (elimina 0 xs) = xs
    rfl
  | succ m HI =>
    -- m : ℕ
    -- HI : ∀ (xs : List α), conc (coge m xs) (elimina m xs) = xs
    -- ⊢ conc (coge (m + 1) xs) (elimina (m + 1) xs) = xs
    cases xs with
    | nil =>
      -- ⊢ conc (coge (m + 1) []) (elimina (m + 1) []) = []
      rfl
    | cons y ys =>
      -- y : α
      -- ys : List α
      -- ⊢ conc (coge (m + 1) (y :: ys))
      --        (elimina (m + 1) (y :: ys))
      --   = y :: ys
      simp [coge, elimina, conc, HI]

-- 2ª demostración
-- ===============

example : conc (coge n xs) (elimina n xs) = xs :=
by
  induction n generalizing xs
            <;> cases xs
            <;> simp_all [coge, elimina, conc]

-- 3ª demostración (detallada)
-- ===========================

example : conc (coge n xs) (elimina n xs) = xs :=
by
  induction n generalizing xs with
  | zero =>
    -- ⊢ conc (coge 0 xs) (elimina 0 xs) = xs
    calc conc (coge 0 xs) (elimina 0 xs)
         = conc [] xs :=
             by simp [coge, elimina]
       _ = xs :=
             by simp [conc]
  | succ m HI =>
    -- m : ℕ
    -- HI : ∀ (xs : List α), conc (coge m xs) (elimina m xs) = xs
    -- ⊢ conc (coge (m + 1) xs) (elimina (m + 1) xs) = xs
    cases xs with
    | nil =>
      -- ⊢ conc (coge (m + 1) []) (elimina (m + 1) []) = []
      calc conc (coge (m + 1) []) (elimina (m + 1) [])
           = conc [] [] :=
               by simp [coge, elimina]
         _ = [] :=
               by simp [conc]
    | cons y ys =>
      -- y : α
      -- ys : List α
      -- ⊢ conc (coge (m + 1) (y :: ys))
      --        (elimina (m + 1) (y :: ys))
      --   = y :: ys
      calc conc (coge (m + 1) (y :: ys))
                (elimina (m + 1) (y :: ys))
           = conc (y :: coge m ys) (elimina m ys) :=
               by simp [coge, elimina]
         _ = y :: conc (coge m ys) (elimina m ys) :=
               by simp [conc]
         _ = y :: ys :=
               by rw [HI ys]
