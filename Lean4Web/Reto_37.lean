-- Reto_37.lean
-- Las sucesiones crecientes y acotadas superiormente son de Cauchy.
-- José A. Alonso Jiménez <https://jaalonso.github.io>
-- Sevilla, 6-noviembre-2026
-- ---------------------------------------------------------------

-- ---------------------------------------------------------------
-- Demostrar que las sucesiones crecientes y acotadas superiormente
-- son sucesiones de Cauchy.
-- ---------------------------------------------------------------

-- Demostración en lenguaje natural
-- ================================

-- Sea a creciente y acotada superiormente. Lo demostraremos por
-- reducción al absurdo: supongamos que a no es de
-- Cauchy y lleguemos a una contradicción.
--
-- Por estar la sucesión a acotada superiormente, existe un M ∈ X
-- tal que
--    ∀ n, a(n) ≤ M                                             (1)
-- Por el lema del crecimiento lineal de los huecos de las
-- sucesiones crecientes que no son de Cauchy (del Reto 36),
-- existen ε y σ tales que
--    0 < ε
--    ∀ k, k · ε ≤ a(σᵏ(0)) - a(0)                              (2)
-- Por la propiedad arquimediana, existe k ∈ ℕ tal que
--    M - a(0) < k · ε                                          (3)
-- Para obtener una contradicción, demostraremos que
--    M < M
-- En efecto,
--    M = (M - a(0)) + a(0)          [por álgebra]
--      < k · ε + a(0)               [por (3)]
--      ≤ (a(σᵏ(0)) - a(0)) + a(0)   [por (2)]
--      = a(σᵏ(0))                   [por álgebra]
--      ≤ M                          [por (1)]
--
-- Variante. En lugar de la propiedad arquimediana se puede usar la
-- función suelo: basta tomar
--    k = ⌊(M - a(0)) / ε⌋ + 1
-- ya que entonces (M - a(0)) / ε < k y, por tanto, se cumple (3).

-- Demostraciones en Lean 4
-- ========================

import Mathlib.Tactic

def IsCauchy {X : Type*} [AddGroup X] [Lattice X] (a : ℕ → X) : Prop :=
  ∀ (ε : X), 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, |a m - a n| < ε

def SeqBddAbove {X : Type*} [LE X] (a : ℕ → X) : Prop :=
  ∃ M : X, ∀ n, a n ≤ M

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

-- 1ª demostración
-- ===============

example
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
  obtain ⟨k, hk⟩ := exists_lt_nsmul hε (M - a 0)
  -- k : ℕ
  -- hk : M - a 0 < k • ε
  rw [nsmul_eq_mul] at hk
  -- hk : M - a 0 < ↑k * ε
  linarith [hσ k, hM (σ^[k] 0)]

-- 2ª demostración
-- ===============

example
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
  obtain ⟨k, hk⟩ := exists_lt_nsmul hε (M - a 0)
  -- k : ℕ
  -- hk : M - a 0 < k • ε
  rw [nsmul_eq_mul] at hk
  -- hk : M - a 0 < ↑k * ε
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

-- 3ª demostración
-- ===============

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

-- 4ª demostración
-- ===============

example
  [FloorSemiring X]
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
  set k := ⌊(M - a 0) / ε⌋₊ + 1
  have h3 : (M - a 0) / ε < k := Nat.lt_succ_floor ((M - a 0) / ε)
  have h4 : M - a 0 < k * ε := (div_lt_iff₀ hε).mp h3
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
