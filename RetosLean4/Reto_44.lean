-- Reto_44.lean
-- La suma de los n primeros impares es n²
-- José A. Alonso Jiménez <https://jaalonso.github.io>
-- Sevilla, 30-diciembre-2026
-- ---------------------------------------------------------------

-- ---------------------------------------------------------------
-- La suma de los n primeros números impares se define por:
--    sumaImpares(0)   = 0
--    sumaImpares(n+1) = sumaImpares(n) + (2n+1).
--
-- Por ejemplo, sumaImpares(5) = 1+3+5+7+9 = 25.
--
-- Demostrar que para todo n ∈ ℕ,
--    sumaImpares(n) = n².
--
-- Para ello, completar la siguiente teoría en Lean 4:
--    import Mathlib.Tactic
--
--    def sumaImpares : Nat → Nat
--      | 0 => 0
--      | n + 1 => sumaImpares n + (2 * n + 1)
--
--    variable (n : Nat)
--
--    example : sumaImpares n = n ^ 2 := by
--      sorry
-- ---------------------------------------------------------------

-- Demostración en lenguaje natural
-- ================================
--
-- Se prueba por inducción sobre n.
--
-- Caso base. Se tiene
--    sumaImpares(0)
--    = 0                       [por definición de sumaImpares]
--    = 0²                      [por álgebra]
--
-- Paso inductivo. Supongamos que
--    sumaImpares(n) = n ^ 2.                                    (ih)
-- Entonces,
--    sumaImpares(n+1)
--    = sumaImpares(n) + (2n+1) [por definición de sumaImpares]
--    = n² + 2n + 1             [por ih]
--    = (n+1)².                 [por álgebra]
--
-- Por inducción, la igualdad se cumple para todo n.

-- Demostraciones en Lean 4
-- ========================

import Mathlib.Tactic

def sumaImpares : Nat → Nat
  | 0 => 0
  | n + 1 => sumaImpares n + (2 * n + 1)

variable (n : Nat)

-- 1ª demostración
-- ===============

example : sumaImpares n = n ^ 2 :=
by
  induction n <;> grind [sumaImpares]

-- 2ª demostración
-- ===============

example : sumaImpares n = n ^ 2 :=
by
  induction n with
  | zero =>
    -- ⊢ sumaImpares 0 = 0 ^ 2
    grind [sumaImpares]
  | succ m ih =>
    -- m : ℕ
    -- ih : sumaImpares m = m ^ 2
    -- ⊢ sumaImpares (m + 1) = (m + 1) ^ 2
    grind [sumaImpares]

-- 3ª demostración
-- ===============

example : sumaImpares n = n ^ 2 :=
by
  induction n with
  | zero =>
    -- ⊢ sumaImpares 0 = 0 ^ 2
    rfl
  | succ m ih =>
    -- m : ℕ
    -- ih : sumaImpares m = m ^ 2
    -- ⊢ sumaImpares (m + 1) = (m + 1) ^ 2
    simp [sumaImpares, ih]
    -- ⊢ m ^ 2 + (2 * m + 1) = (m + 1) ^ 2
    ring

-- 4ª demostración
-- ===============

example : sumaImpares n = n ^ 2 :=
by
  induction n with
  | zero =>
    -- ⊢ sumaImpares 0 = 0 ^ 2
    calc sumaImpares 0
         = 0            := rfl
       _ = 0 ^ 2        := by ring
  | succ m ih =>
    -- m : ℕ
    -- ih : sumaImpares m = m ^ 2
    -- ⊢ sumaImpares (m + 1) = (m + 1) ^ 2
    calc sumaImpares (m + 1)
         = sumaImpares m + (2 * m + 1) := rfl
       _ = m ^ 2 + (2 * m + 1)         := by rw [ih]
       _ = (m + 1) ^ 2                 := by ring

-- 5ª demostración
-- ===============

example : sumaImpares n = n ^ 2 := by
  induction n with
  | zero =>
    -- ⊢ sumaImpares 0 = 0 ^ 2
    calc sumaImpares 0
         = 0            := rfl
       _ = 0 ^ 2        := (zero_pow two_ne_zero).symm
  | succ m ih =>
    -- m : ℕ
    -- ih : sumaImpares m = m ^ 2
    -- ⊢ sumaImpares (m + 1) = (m + 1) ^ 2
    calc sumaImpares (m + 1)
         = sumaImpares m + (2 * m + 1) := rfl
       _ = m ^ 2 + (2 * m + 1)         := congrArg (· + (2 * m + 1)) ih
       _ = (m + 1) ^ 2                 := by ring
