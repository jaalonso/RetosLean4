-- Reto_39.lean
-- Las sucesiones decrecientes y acotadas inferiormente son de Cauchy.
-- José A. Alonso Jiménez <https://jaalonso.github.io>
-- Sevilla, 18-diciembre-2026
-- ---------------------------------------------------------------

-- ---------------------------------------------------------------
-- Demostrar que las sucesiones decrecientes y acotadas
-- inferiormente son sucesiones de Cauchy.
-- ---------------------------------------------------------------

-- Demostración en lenguaje natural
-- ================================

-- Sea a decreciente y acotada inferiormente. Entonces existe un M
-- tal que
--    ∀ n, M ≤ a(n)                                              (1)
-- Consideremos la sucesión -a. Veamos que es creciente y acotada
-- superiormente:
-- + Creciente: si m ≤ n, entonces a(n) ≤ a(m) por ser a decreciente
--   y, por tanto, -a(m) ≤ -a(n).
-- + Acotada superiormente: por (1), -a(n) ≤ -M para todo n.
--
-- Por el Reto 37, -a es de Cauchy. Por el Reto 38, -(-a) también
-- lo es. Como -(-a) = a, se concluye que a es de Cauchy.

-- Demostraciones en Lean 4
-- ========================

import Mathlib.Tactic

import Mathlib.Algebra.Order.Archimedean.Defs

def IsCauchy {X : Type*} [AddGroup X] [Lattice X] (a : ℕ → X) : Prop :=
  ∀ (ε : X), 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, |a m - a n| < ε

def SeqBddAbove {X : Type*} [LE X] (a : ℕ → X) : Prop :=
  ∃ M : X, ∀ n, a n ≤ M

def SeqBddBelow {X : Type*} [LE X] (a : ℕ → X) : Prop :=
  ∃ M : X, ∀ n, M ≤ a n

variable {X : Type*} [Field X]
                     [LinearOrder X]
                     [IsStrictOrderedRing X]
                     [Archimedean X]
variable {a : ℕ → X}

-- Lema del reto 35
-- ================

lemma exists_ordered_gap_of_not_isCauchy
  {X : Type*} [CommRing X] [LinearOrder X]
  {a : ℕ → X}
  (hC : ¬ IsCauchy a)
  : ∃ ε : X, 0 < ε ∧ ∀ (N : ℕ), ∃ n ≥ N, ∃ m ≥ n, ε ≤ |a m - a n| :=
by
  unfold IsCauchy at hC
  -- hC : ¬∀ (ε : X), 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N, |a m - a n| < ε
  push Not at hC
  -- hC : ∃ ε, 0 < ε ∧ ∀ (N : ℕ), ∃ n ≥ N, ∃ m ≥ N, ε ≤ |a m - a n|
  obtain ⟨ε, hε1, hε2⟩ := hC
  -- ε : X
  -- hε1 : 0 < ε
  -- hε2 : ∀ (N : ℕ), ∃ n ≥ N, ∃ m ≥ N, ε ≤ |a m - a n|
  refine ⟨ε, hε1, fun N => ?_⟩
  -- N : ℕ
  -- ⊢ ∃ n ≥ N, ∃ m ≥ n, ε ≤ |a m - a n|
  obtain ⟨n, hn, m, hm, h⟩ := hε2 N
  -- n : ℕ
  -- hn : n ≥ N
  -- m : ℕ
  -- hm : m ≥ N
  -- h : ε ≤ |a m - a n|
  rcases le_total n m with hnm1 | hmn2
  · -- hnm1 : n ≤ m
    exact ⟨n, hn, m, hnm1, h⟩
  · -- hmn2 : m ≤ n
    exact ⟨m, hm, n, hmn2, by rwa [abs_sub_comm]⟩

-- Lema del reto 36
-- ================

theorem exists_linear_growth
  {X : Type*} [CommRing X]
              [LinearOrder X]
              [IsStrictOrderedRing X]
  {a : ℕ → X}
  (ha : Monotone a)
  (hC : ¬ IsCauchy a)
  : ∃ (ε : X) (σ : ℕ → ℕ), 0 < ε ∧ ∀ k : ℕ, k * ε ≤ a (σ^[k] 0) - a 0 :=
by
  obtain ⟨ε, hε1, hε2⟩ := exists_ordered_gap_of_not_isCauchy hC
  -- ε : X
  -- hε1 : 0 < ε
  -- hε2 : ∀ (N : ℕ), ∃ n ≥ N, ∃ m ≥ n, ε ≤ |a m - a n|
  choose τ hτ σ hσ hgap using hε2
  -- τ : ℕ → ℕ
  -- hτ : ∀ (N : ℕ), τ N ≥ N
  -- σ : ℕ → ℕ
  -- hσ : ∀ (N : ℕ), σ N ≥ τ N
  -- hgap : ∀ (N : ℕ), ε ≤ |a (σ N) - a (τ N)|
  refine ⟨ε, σ, hε1, fun k => ?_⟩
  -- ⊢ ↑k * ε ≤ a (σ^[k] 0) - a 0
  induction k with
  | zero =>
    -- ⊢ ↑0 * ε ≤ a (σ^[0] 0) - a 0
    push_cast
    -- ⊢ 0 * ε ≤ a (σ^[0] 0) - a 0
    calc 0 * ε
         = 0                  := zero_mul ε
       _ ≤ 0                  := le_refl 0
       _ = a 0 - a 0          := (sub_self (a 0)).symm
       _ = a (σ^[0] 0) - a 0  := rfl
  | succ k ih =>
    -- k : ℕ
    -- ih : ↑k * ε ≤ a (σ^[k] 0) - a 0
    -- ⊢ ↑(k + 1) * ε ≤ a (σ^[k + 1] 0) - a 0
    push_cast
    -- ⊢ (↑k + 1) * ε ≤ a (σ^[k + 1] 0) - a 0
    set m := σ^[k] 0
    calc (k + 1) * ε
         = k * ε + ε :=
             by ring
       _ ≤ (a m - a 0) + |a (σ m) - a (τ m)| :=
             add_le_add ih (hgap m)
       _ = (a m - a 0) + (a (σ m) - a (τ m)) :=
             by rw [abs_of_nonneg (sub_nonneg.mpr (ha (hσ m)))]
       _ = (a m - a (τ m)) + (a (σ m) - a 0) :=
             by ring
       _ ≤ 0 + (a (σ m) - a 0) :=
             add_le_add_left (sub_nonpos.mpr (ha (hτ m)))
                             (a (σ m) - a 0)
       _ = a (σ m) - a 0 :=
             zero_add (a (σ m) - a 0)
       _ = a (σ^[k + 1] 0) - a 0 :=
             by rw [Function.iterate_succ_apply']

-- Lema del reto 37
-- ================

theorem IsCauchy_of_Monotone_of_SeqBddAbove
  {X : Type*} [Field X]
              [LinearOrder X]
              [IsStrictOrderedRing X]
              [Archimedean X]
  {a : ℕ → X}
  (h1 : Monotone a)
  (h2 : SeqBddAbove a)
  : IsCauchy a :=
by
  by_contra hC
  -- hC : ¬IsCauchy a
  -- ⊢ False
  obtain ⟨M, hM⟩ := h2
  -- M : X
  -- hM : ∀ (n : ℕ), a n ≤ M
  obtain ⟨ε, σ, hε, hσ⟩ :=
    exists_linear_growth h1 hC
  -- ε : X
  -- σ : ℕ → ℕ
  -- hε : 0 < ε
  -- hσ : ∀ (k : ℕ), ↑k * ε ≤ a (σ^[k] 0) - a 0
  obtain ⟨k, hk⟩ := exists_nat_gt ((M - a 0) / ε)
  -- k : ℕ
  -- hk : (M - a 0) / ε < ↑k
  have h3 : M - a 0 < k * ε := (div_lt_iff₀ hε).mp hk
  apply lt_irrefl M
  -- ⊢ M < M
  calc M
       = (M - a 0) + a 0 :=
           (sub_add_cancel M (a 0)).symm
     _ < k * ε + a 0 :=
           by linarith
     _ ≤ (a (σ^[k] 0) - a 0) + a 0 :=
           by linarith [hσ k]
     _ = a (σ^[k] 0) :=
           sub_add_cancel (a (σ^[k] 0)) (a 0)
     _ ≤ M :=
           hM (σ^[k] 0)

-- Lema del reto 38
-- ================

theorem isCauchy_neg
  {X : Type*} [AddCommGroup X] [Lattice X]
  {a : ℕ → X}
  (ha : IsCauchy a)
  : IsCauchy (-a) :=
by
  intro ε hε
  -- ε : X
  -- hε : 0 < ε
  -- ⊢ ∃ N, ∀ n ≥ N, ∀ m ≥ N, |(-a) m - (-a) n| < ε
  obtain ⟨N, hN⟩ := ha ε hε
  -- N : ℕ
  -- hN : ∀ n ≥ N, ∀ m ≥ N, |a m - a n| < ε
  refine ⟨N, fun n hn m hm => ?_⟩
  -- n : ℕ
  -- hn : n ≥ N
  -- m : ℕ
  -- hm : m ≥ N
  -- ⊢ |(-a) m - (-a) n| < ε
  calc |(-a) m - (-a) n|
       = |(- a m) - (- a n)| := rfl
     _ = |-(a m - a n)|      := congrArg abs (neg_sub' (a m) (a n)).symm
     _ = |a m - a n|         := abs_neg (a m - a n)
     _ < ε                   := hN n hn m hm

-- 1ª demostración
-- ===============

example
  (ha1 : Antitone a)
  (ha2 : SeqBddBelow a)
  : IsCauchy a :=
by
  obtain ⟨M, hM⟩ := ha2
  -- M : X
  -- hM : ∀ (n : ℕ), M ≤ a n
  have hb1 : Monotone (-a) := Antitone.neg ha1
  have hb2 : SeqBddAbove (-a) := by
    refine ⟨-M, fun n => ?_⟩
    -- n : ℕ
    -- ⊢ (-a) n ≤ -M
    simpa using hM n
  have hb3 : IsCauchy (-a) := IsCauchy_of_Monotone_of_SeqBddAbove hb1 hb2
  have hb4 : IsCauchy (-(-a)) := isCauchy_neg hb3
  simpa using hb4

-- 2ª demostración
-- ===============

theorem IsCauchy_of_Antitone_of_SeqBddBelow
  {X : Type*} [Field X]
              [LinearOrder X]
              [IsStrictOrderedRing X]
              [Archimedean X]
  {a : ℕ → X}
  (ha1 : Antitone a)
  (ha2 : SeqBddBelow a)
  : IsCauchy a :=
by
  obtain ⟨M, hM⟩ := ha2
  -- M : X
  -- hM : ∀ (n : ℕ), M ≤ a n
  have hb1 : Monotone (-a) := by
    intro m n h
    -- m n : ℕ
    -- h : m ≤ n
    -- ⊢ (-a) m ≤ (-a) n
    have h' : a n ≤ a m := ha1 h
    calc (-a) m
         = -(a m) := rfl
       _ ≤ -(a n) := neg_le_neg_iff.mpr h'
       _ = (-a) n := rfl
  have hb2 : SeqBddAbove (-a) := by
    refine ⟨-M, fun n => ?_⟩
    -- n : ℕ
    -- ⊢ (-a) n ≤ -M
    calc (-a) n
         = -(a n) := rfl
       _ ≤ -M     := neg_le_neg_iff.mpr (hM n)
  have hb3 : IsCauchy (-a) := IsCauchy_of_Monotone_of_SeqBddAbove hb1 hb2
  have hb4 : IsCauchy (-(-a)) := isCauchy_neg hb3
  have h5 : (-(-a)) = a := neg_neg a
  rw [h5] at hb4
  -- hb4 : IsCauchy a
  exact hb4
