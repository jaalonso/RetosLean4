-- Reto_40.lean
-- La sucesión 1/n es de Cauchy, pero no es creciente ni decreciente.
-- José A. Alonso Jiménez <https://jaalonso.github.io>
-- Sevilla, 21-diciembre-2026
-- ---------------------------------------------------------------

-- ---------------------------------------------------------------
-- Demostrar que la sucesión 1/n es de Cauchy, pero no es creciente
-- ni decreciente (teniendo en cuenta que, en Lean, 1/0 = 0).
-- ---------------------------------------------------------------

-- Demostración en lenguaje natural
-- ================================

-- Sea a la sucesión definida por a(n) = 1/n, para todo n ∈ ℕ.
-- Hay que demostrar tres propiedades:
--    (1) a es de Cauchy,
--    (2) a no es creciente,
--    (3) a no es decreciente.
--
-- Prueba de (1). Por el reto 1, la sucesión a converge a 0, luego
-- es convergente. Por el reto 19, toda sucesión convergente es de
-- Cauchy. Por tanto, a es de Cauchy.
--
-- Prueba de (2). Para ver que a no es creciente basta ver que
-- 1 ≤ 2 pero
--    a(2) = 1/2 < 1 = 1/1 = a(1).
--
-- Prueba de (3). Para ver que a no es decreciente basta ver que
-- 0 ≤ 1 pero
--    a(0) = 1/0 = 0 < 1 = 1/1 = a(1)
-- (en donde hemos usado que, en Lean, la división por cero está
-- definida y 1/0 = 0).

-- Demostraciones en Lean 4
-- ========================

import Mathlib.Tactic

def SeqLim (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, |a n - L| < ε

def SeqConv (a : ℕ → ℝ) : Prop :=
  ∃ L, SeqLim a L

def IsCauchy {X : Type*} [AddGroup X] [Lattice X] (a : ℕ → X) : Prop :=
  ∀ (ε : X), 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, |a m - a n| < ε

variable {a : ℕ → ℝ}

-- Lema del reto 19
-- ================

variable {u : ℕ → ℝ}

theorem isCauchy_of_SeqConv
  (h : SeqConv u)
  : IsCauchy u :=
by
  intros ε hε
  -- ε : ℝ
  -- hε : 0 < ε
  -- ⊢ ∃ N, ∀ n ≥ N, ∀ m ≥ N, |u m - u n| < ε
  obtain ⟨a, ha⟩ := h
  -- a : ℝ
  -- ha : SeqLim u a
  obtain ⟨N, hN⟩ := ha (ε/2) (half_pos hε)
  -- N : ℕ
  -- hN : ∀ n ≥ N, |u n - a| < ε / 2
  use N
  -- ⊢ ∀ n ≥ N, ∀ m ≥ N, |u m - u n| < ε
  intros n hn m hm
  -- n : ℕ
  -- hn : n ≥ N
  -- m : ℕ
  -- hm : m ≥ N
  -- ⊢ |u m - u n| < ε
  calc |u m - u n|
       = |(u m - a) + (a - u n)| :=
           congrArg abs (sub_add_sub_cancel (u m) a (u n)).symm
     _ ≤ |u m - a|  + |a - u n| :=
           abs_add_le (u m - a) (a - u n)
     _ = |u m - a|  + |u n - a| :=
           congrArg (|u m - a| + ·) (abs_sub_comm a (u n))
     _ < ε / 2 + ε / 2 :=
           add_lt_add (hN m hm) (hN n hn)
     _ = ε :=
           add_halves ε

-- Lemas del reto 1
-- ================

variable (a : ℕ → ℝ)

lemma L1_2_1
  {n : ℕ}
  : 0 ≤ 1 / (n : ℝ) :=
by
  -- ⊢ 0 ≤ 1 / ↑n
  apply div_nonneg
  · -- ⊢ 0 ≤ 1
    exact zero_le_one
  · -- ⊢ 0 ≤ ↑n
    exact Nat.cast_nonneg n

lemma L1_2_2
  {n : ℕ}
  : |1 / (n : ℝ)| = 1 / n :=
by
  apply abs_of_nonneg
  -- ⊢ 0 ≤ 1 / ↑n
  exact L1_2_1

lemma L1_2_3
  {ε : ℝ}
  (hε : ε > 0)
  {k : ℕ}
  (hk : 1 / ε < k)
  : 0 < (k : ℝ) :=
by calc
  (0 : ℝ) < 1 / ε := one_div_pos.mpr hε
  _       < k     := hk

lemma L1_2_4
  {ε : ℝ}
  (hε : ε > 0)
  {k n : ℕ}
  (hk : 1 / ε < k)
  (hn : n ≥ k)
  : 1 / (n : ℝ) ≤ 1 / (k : ℝ) :=
by
  apply one_div_le_one_div_of_le
  · -- ⊢ 0 < ↑k
    exact L1_2_3 hε hk
  · -- ⊢ ↑k ≤ ↑n
    exact Nat.cast_le.mpr hn

lemma L1_2_5
  {ε : ℝ}
  (hε : ε > 0)
  {k : ℕ}
  (hk : 1 / ε < k)
  : 1 / (k : ℝ) < ε :=
by
  apply (one_div_lt _ _).mp
  · -- ⊢ 1 / ε < ↑k
    exact RCLike.ofReal_lt_ofReal.mp hk
  · -- ⊢ 0 < ε
    exact RCLike.ofReal_pos.mp hε
  · -- ⊢ 0 < ↑k
    exact L1_2_3 hε hk

theorem seqLim_zero_of_eq_one_div
  (ha : ∀ n, a n = 1 / n)
  : SeqLim a 0 :=
by
  intro ε hε
  -- ε : ℝ
  -- hε : ε > 0
  -- ⊢ ∃ k, ∀ n ≥ k, |a n - 0| < ε
  have h1 : ∃ (k : ℕ), 1 / ε < k := exists_nat_gt (1 / ε)
  obtain ⟨k, hk⟩ := h1
  -- k : ℕ
  -- hk : 1 / ε < ↑k
  use k
  -- ⊢ ∀ n ≥ k, |a n - 0| < ε
  intro n hn
  -- n : ℕ
  -- hn : n ≥ k
  -- ⊢ |a n - 0| < ε
  calc |a n - 0|
       = |a n|         := by simp [sub_zero]
     _ = |1 / (n : ℝ)| := by rw [ha]
     _ = 1 / n         := L1_2_2
     _ ≤ 1 / k         := L1_2_4 hε hk hn
     _ < ε             := L1_2_5 hε hk

-- 1ª demostración
-- ===============

example
  (ha : ∀ n, a n = 1 / n)
  : IsCauchy a ∧ ¬ Monotone a ∧ ¬ Antitone a :=
by
  split_ands
  · -- ⊢ IsCauchy a
    apply isCauchy_of_SeqConv
    -- ⊢ SeqConv a
    use 0
    -- ⊢ SeqLim a 0
    apply seqLim_zero_of_eq_one_div a ha
  · -- ⊢ ¬Monotone a
    unfold Monotone
    -- ⊢ ¬∀ ⦃a_1 b : ℕ⦄, a_1 ≤ b → a a_1 ≤ a b
    push Not
    -- ⊢ ∃ a_1 b, a_1 ≤ b ∧ a b < a a_1
    use 1, 2
    -- ⊢ 1 ≤ 2 ∧ a 2 < a 1
    constructor
    · -- ⊢ 1 ≤ 2
      norm_num
    · -- a 2 < a 1
      calc a 2
           = 1 / (2 : ℝ) := by norm_num [ha]
         _ < 1 / (1 : ℝ) := by norm_num
         _ = a 1         := by norm_num [ha]
  · -- ⊢ ¬Antitone a
    unfold Antitone
    -- ⊢ ¬∀ ⦃a_1 b : ℕ⦄, a_1 ≤ b → a b ≤ a a_1
    push Not
    -- ⊢ ∃ a_1 b, a_1 ≤ b ∧ a a_1 < a b
    use 0, 1
    -- ⊢ 0 ≤ 1 ∧ a 0 < a 1
    constructor
    · -- ⊢ 0 ≤ 1
      norm_num
    · -- ⊢ a 0 < a 1
      calc a 0
           = 1 / 0 := by simp [ha]
         _ = 0     := by simp
         _ < 1 / 1 := by norm_num
         _ = a 1   := by simp [ha]

-- 2ª demostración
-- ===============

example
  (ha : ∀ n, a n = 1 / n)
  : IsCauchy a ∧ ¬ Monotone a ∧ ¬ Antitone a :=
by
  split_ands
  · -- ⊢ IsCauchy a
    exact isCauchy_of_SeqConv ⟨0, seqLim_zero_of_eq_one_div a ha⟩
  · -- ⊢ ¬Monotone a
    unfold Monotone
    -- ⊢ ¬∀ ⦃a_1 b : ℕ⦄, a_1 ≤ b → a a_1 ≤ a b
    push Not
    -- ⊢ ∃ a_1 b, a_1 ≤ b ∧ a b < a a_1
    exact ⟨1, 2, by norm_num, by norm_num [ha]⟩
  · -- ⊢ ¬Antitone a
    unfold Antitone
    -- ⊢ ¬∀ ⦃a_1 b : ℕ⦄, a_1 ≤ b → a b ≤ a a_1
    push Not
    -- ⊢ ∃ a_1 b, a_1 ≤ b ∧ a a_1 < a b
    exact ⟨0, 1, by norm_num, by norm_num [ha]⟩

-- 3ª demostración
-- ===============

example
  (ha : ∀ n, a n = 1 / n)
  : IsCauchy a ∧ ¬ Monotone a ∧ ¬ Antitone a :=
by
  refine ⟨isCauchy_of_SeqConv ⟨0, seqLim_zero_of_eq_one_div a ha⟩, ?_, ?_⟩
  · -- ⊢ ¬Monotone a
    intro h
    -- h : Monotone a
    -- ⊢ False
    have ha12 : a 1 ≤ a 2 := h (show 1 ≤ 2 by norm_num)
    norm_num [ha] at ha12
  · -- ⊢ ¬Antitone a
    intro h
    -- h : Antitone a
    -- ⊢ False
    have ha10 : a 1 ≤ a 0 := h (show 0 ≤ 1 by norm_num)
    norm_num [ha] at ha10

-- 4ª demostración
-- ===============

example
  (ha : ∀ n, a n = 1 / n)
  : IsCauchy a ∧ ¬ Monotone a ∧ ¬ Antitone a :=
by
  have h0 : a 0 = 0 :=
    calc a 0
         = 1 / ((0 : ℕ) : ℝ) := ha 0
       _ = 1 / 0             := by rw [Nat.cast_zero]
       _ = 0                 := div_zero 1
  have h1 : a 1 = 1 :=
    calc a 1
         = 1 / ((1 : ℕ) : ℝ) := ha 1
       _ = 1 / 1             := by rw [Nat.cast_one]
       _ = 1                 := div_one 1
  have h2 : a 2 = 1 / 2 :=
    calc a 2
         = 1 / ((2 : ℕ) : ℝ) := ha 2
       _ = 1 / 2             := by rw [Nat.cast_ofNat]
  split_ands
  · -- ⊢ IsCauchy a
    apply isCauchy_of_SeqConv
    -- ⊢ SeqConv a
    use 0
    -- ⊢ SeqLim a 0
    apply seqLim_zero_of_eq_one_div a ha
  · -- ⊢ ¬Monotone a
    unfold Monotone
    -- ⊢ ¬∀ ⦃a_1 b : ℕ⦄, a_1 ≤ b → a a_1 ≤ a b
    push Not
    -- ⊢ ∃ a_1 b, a_1 ≤ b ∧ a b < a a_1
    use 1, 2
    -- ⊢ 1 ≤ 2 ∧ a 2 < a 1
    constructor
    · -- ⊢ 1 ≤ 2
      norm_num
    · -- a 2 < a 1
      calc a 2
           = 1 / 2       := h2
         _ < 1 / 1       := one_div_lt_one_div_of_lt zero_lt_one one_lt_two
         _ = 1           := div_one 1
         _ = a 1         := h1.symm
  · -- ⊢ ¬Antitone a
    unfold Antitone
    -- ⊢ ¬∀ ⦃a_1 b : ℕ⦄, a_1 ≤ b → a b ≤ a a_1
    push Not
    -- ⊢ ∃ a_1 b, a_1 ≤ b ∧ a a_1 < a b
    use 0, 1
    -- ⊢ 0 ≤ 1 ∧ a 0 < a 1
    constructor
    · -- ⊢ 0 ≤ 1
      norm_num
    · -- ⊢ a 0 < a 1
      calc a 0
           = 0   := h0
         _ < 1   := zero_lt_one
         _ = a 1 := h1.symm
