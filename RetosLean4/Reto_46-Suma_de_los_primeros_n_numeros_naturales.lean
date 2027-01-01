-- Reto_46-Suma_de_los_primeros_n_numeros_naturales.lean
-- Pruebas de "0 + 1 + 2 + 3 + ··· + n = n(n + 1)/2"
-- Sevilla, 4 de enero de 2027
-- ----------------------------------------------------------------

-- ----------------------------------------------------------------
-- Demostrar que la suma de los números naturales
--    0 + 1 + 2 + 3 + ··· + n
-- es n(n + 1)/2.
--
-- Para ello, completar la siguiente teoría en Lean 4
--    import Mathlib.Tactic
--
--    variable (n : ℕ)
--
--    def suma : ℕ → ℕ
--      | 0     => 0
--      | n + 1 => suma n + (n+1)
--
--    example :
--      2 * suma n = n * (n + 1) :=
--    by sorry
-- ----------------------------------------------------------------

-- Demostración en lenguaje natural
-- ================================

-- Sea
--    s(n) = 0 + 1 + 2 + 3 + ··· + n
-- Tenemos que demostrar que
--    s(n) = n(n + 1)/2
-- o, equivalentemente, que
--    2s(n) = n(n + 1)
-- Lo haremos por inducción sobre n.
--
-- Caso base: Sea n = 0. Entonces,
--    2s(n) = 2s(0)
--          = 2·0
--          = 0
--          = 0·(0 + 1)
--          = n(n + 1)
--
-- Paso de inducción: Sea n = m+1 y supongamos la hipótesis de
-- inducción (HI):
--    2s(m) = m(m+1)
-- Entonces,
--    2s(n) = 2s(m+1)
--          = 2(s(m) + (m+1))
--          = 2s(m) + 2(m+1)
--          = m(m + 1) + 2(m + 1)    [por HI]
--          = (m + 2)(m + 1)
--          = (m + 1)(m + 2)
--          = n(n+1)

-- Demostraciones en Lean 4
-- ========================

import Mathlib.Tactic

variable (n : ℕ)

def suma : ℕ → ℕ
  | 0     => 0
  | n + 1 => suma n + (n+1)

lemma suma_zero : suma 0 = 0 := rfl

lemma suma_succ : suma (n + 1) = suma n + (n+1) := rfl

-- 1ª demostración
-- ===============

example :
  2 * suma n = n * (n + 1) :=
by
  induction n with
  | zero =>
    -- ⊢ 2 * suma 0 = 0 * (0 + 1)
    calc 2 * suma 0
         = 2 * 0       := congrArg (2 * ·) suma_zero
       _ = 0           := mul_zero 2
       _ = 0 * (0 + 1) := (zero_mul (0 + 1)).symm
  | succ m HI =>
    -- m : ℕ
    -- HI : 2 * suma m = m * (m + 1)
    -- ⊢ 2 * suma (m + 1) = (m + 1) * (m + 1 + 1)
    calc 2 * suma (m + 1)
         = 2 * (suma m + (m + 1))    := congrArg (2 * ·) (suma_succ m)
       _ = 2 * suma m + 2 * (m + 1)  := mul_add 2 (suma m) (m + 1)
       _ = m * (m + 1) + 2 * (m + 1) := congrArg (· + 2 * (m + 1)) HI
       _ = (m + 2) * (m + 1)         := (add_mul m 2 (m + 1)).symm
       _ = (m + 1) * (m + 2)         := mul_comm (m + 2) (m + 1)

-- 2ª demostración
-- ===============

example :
  2 * suma n = n * (n + 1) :=
by
  induction n with
  | zero =>
    -- ⊢ 2 * suma 0 = 0 * (0 + 1)
    calc 2 * suma 0
         = 2 * 0       := rfl
       _ = 0           := rfl
       _ = 0 * (0 + 1) := rfl
  | succ m HI =>
    -- m : ℕ
    -- HI : 2 * suma m = m * (m + 1)
    -- ⊢ 2 * suma (m + 1) = (m + 1) * (m + 1 + 1)
    calc 2 * suma (m + 1)
         = 2 * (suma m + (m + 1))    := rfl
       _ = 2 * suma m + 2 * (m + 1)  := by ring
       _ = m * (m + 1) + 2 * (m + 1) := by rw [HI]
       _ = (m + 2) * (m + 1)         := by ring
       _ = (m + 1) * (m + 2)         := by ring

-- 3ª demostración
-- ===============

example :
  2 * suma n = n * (n + 1) :=
by
  induction n with
  | zero =>
    -- ⊢ 2 * suma 0 = 0 * (0 + 1)
    rfl
  | succ m HI =>
    -- m : ℕ
    -- HI : 2 * suma m = m * (m + 1)
    -- ⊢ 2 * suma (m + 1) = (m + 1) * (m + 1 + 1)
    calc 2 * suma (m + 1)
         = 2 * (suma m + (m + 1))    := rfl
       _ = 2 * suma m + 2 * (m + 1)  := by ring
       _ = m * (m + 1) + 2 * (m + 1) := by rw [HI]
       _ = (m + 1) * (m + 2)         := by ring

-- 4ª demostración
-- ===============

example :
  2 * suma n = n * (n + 1) :=
by
  induction n with
  | zero =>
    -- ⊢ 2 * suma 0 = 0 * (0 + 1)
    rfl
  | succ m HI =>
    -- m : ℕ
    -- HI : 2 * suma m = m * (m + 1)
    -- ⊢ 2 * suma (m + 1) = (m + 1) * (m + 1 + 1)
    grind only [suma]

-- 5ª demostración
-- ===============

example :
  2 * suma n = n * (n + 1) :=
by
  induction n <;> grind only [suma]
