-- Reto_45.lean
-- La suma 1 + 2⁰ + 2¹ + … + 2ⁿ es 2ⁿ⁺¹.
-- Sevilla, 1 de enero de 2027
-- ---------------------------------------------------------------

-- ---------------------------------------------------------------
-- Demostrar que para todo n ∈ ℕ,
--    1 + 2⁰ + 2¹ + … + 2ⁿ = 2ⁿ⁺¹
--
-- Para ello, completar la siguiente teoría en Lean 4, en la que
-- (sumaPotenciasDeDosMasUno n) representa la suma
-- 1 + 2⁰ + 2¹ + … + 2ⁿ
--
--    import Mathlib.Tactic
--
--    def sumaPotenciasDeDosMasUno : Nat → Nat
--      | 0 => 2
--      | n + 1 => sumaPotenciasDeDosMasUno n + 2 ^ (n + 1)
--
--    variable (n : Nat)
--
--    example : sumaPotenciasDeDosMasUno n = 2 ^ (n + 1) :=
--    by sorry
-- ---------------------------------------------------------------

-- Demostración en lenguaje natural
-- ================================

-- Se prueba por inducción sobre n.
--
-- Base (n = 0). Se tiene
--    sumaPotenciasDeDosMasUno(0) = 2     [por definición]
--                                = 2⁰⁺¹  [por álgebra]
--
-- Paso inductivo. Supongamos que se verifica para m; es decir,
--    sumaPotenciasDeDosMasUno(m) = 2ᵐ⁺¹                      (HI)
-- y tenemos que demostrar que
--    sumaPotenciasDeDosMasUno(m+1) = 2⁽ᵐ⁺¹⁾⁺¹
-- En efecto,
--    sumaPotenciasDeDosMasUno(m+1)
--    = sumaPotenciasDeDosMasUno(m) + 2ᵐ⁺¹ [por definición]
--    = 2ᵐ⁺¹ + 2ᵐ⁺¹                        [por HI]
--    = 2⁽ᵐ⁺¹⁾⁺¹                           [por álgebra]

-- Demostraciones en Lean 4
-- ========================

import Mathlib.Tactic

variable (n : Nat)

def sumaPotenciasDeDosMasUno : Nat → Nat
  | 0 => 2
  | n + 1 => sumaPotenciasDeDosMasUno n + 2 ^ (n + 1)

-- 1ª demostración
-- ===============

example : sumaPotenciasDeDosMasUno n = 2 ^ (n + 1) :=
by
  induction n <;> grind [sumaPotenciasDeDosMasUno]

-- 2ª demostración
-- ===============

example : sumaPotenciasDeDosMasUno n = 2 ^ (n + 1) :=
by
  induction n with
  | zero =>
    -- ⊢ sumaPotenciasDeDosMasUno 0 = 2 ^ (0 + 1)
    grind [sumaPotenciasDeDosMasUno]
  | succ m HI =>
    -- m : ℕ
    -- HI : sumaPotenciasDeDosMasUno m = 2 ^ (m + 1)
    -- ⊢ sumaPotenciasDeDosMasUno (m + 1) = 2 ^ (m + 1 + 1)
    grind [sumaPotenciasDeDosMasUno]

-- 3ª demostración
-- ===============

example : sumaPotenciasDeDosMasUno n = 2 ^ (n + 1) :=
by
  induction n with
  | zero =>
    -- ⊢ sumaPotenciasDeDosMasUno 0 = 2 ^ (0 + 1)
    rfl
  | succ m HI =>
    -- m : ℕ
    -- HI : sumaPotenciasDeDosMasUno m = 2 ^ (m + 1)
    -- ⊢ sumaPotenciasDeDosMasUno (m + 1) = 2 ^ (m + 1 + 1)
    simp [sumaPotenciasDeDosMasUno]
    -- ⊢ sumaPotenciasDeDosMasUno m + 2 ^ (m + 1) = 2 ^ (m + 1 + 1)
    simp [HI]
    -- ⊢ 2 ^ (m + 1) + 2 ^ (m + 1) = 2 ^ (m + 1 + 1)
    omega

-- 4ª demostración
-- ===============

example : sumaPotenciasDeDosMasUno n = 2 ^ (n + 1) :=
by
  induction n with
  | zero =>
    -- ⊢ sumaPotenciasDeDosMasUno 0 = 2 ^ (0 + 1)
    calc sumaPotenciasDeDosMasUno 0
         = 2                         := by rfl
       _ = 2 ^ (0 + 1)               := by omega
  | succ m HI =>
    -- m : ℕ
    -- HI : sumaPotenciasDeDosMasUno m = 2 ^ (m + 1)
    -- ⊢ sumaPotenciasDeDosMasUno (m + 1) = 2 ^ (m + 1 + 1)
    calc sumaPotenciasDeDosMasUno (m + 1)
        = sumaPotenciasDeDosMasUno m + 2 ^ (m + 1) :=
            by rfl
      _ = 2 ^ (m + 1) + 2 ^ (m + 1) :=
            by rw [HI]
      _ = 2 ^ ((m + 1) + 1) :=
            by ring

-- 5ª demostración
-- ===============

example : sumaPotenciasDeDosMasUno n = 2 ^ (n + 1) :=
by
  induction n with
  | zero =>
    -- ⊢ sumaPotenciasDeDosMasUno 0 = 2 ^ (0 + 1)
    calc sumaPotenciasDeDosMasUno 0
         = 2                         := by rfl
       _ = 2 ^ (0 + 1)               := by omega
  | succ m HI =>
    -- m : ℕ
    -- HI : sumaPotenciasDeDosMasUno m = 2 ^ (m + 1)
    -- ⊢ sumaPotenciasDeDosMasUno (m + 1) = 2 ^ (m + 1 + 1)
    calc sumaPotenciasDeDosMasUno (m + 1)
        = sumaPotenciasDeDosMasUno m + 2 ^ (m + 1) :=
            by rfl
      _ = 2 ^ (m + 1) + 2 ^ (m + 1) :=
            congrArg (· + 2 ^ (m + 1)) HI
      _ = 2 ^ ((m + 1) + 1) :=
            (Nat.two_pow_succ (m + 1)).symm
