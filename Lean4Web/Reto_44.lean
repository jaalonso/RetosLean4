-- Reto_44.lean
-- Toda sucesión de Cauchy en ℚ converge en ℝ.
-- José A. Alonso Jiménez <https://jaalonso.github.io>
-- Sevilla, 24-noviembre-2026
-- ---------------------------------------------------------------

-- ---------------------------------------------------------------
-- Demostrar que toda sucesión de Cauchy en ℚ converge en ℝ.
-- ---------------------------------------------------------------

import Mathlib.Tactic

def SeqLim (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, |a n - L| < ε

def SeqConv (a : ℕ → ℝ) : Prop :=
  ∃ L, SeqLim a L

def IsCauchy {X : Type*} [AddGroup X] [Lattice X] (a : ℕ → X) : Prop :=
  ∀ (ε : X), 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, |a m - a n| < ε

lemma cauchySeq_of_isCauchy
  {a : ℕ → ℚ}
  (ha : IsCauchy a)
  : CauchySeq (fun n => (a n : ℝ)) :=
by
  rw [Metric.cauchySeq_iff]
  -- ⊢ ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist ↑(a m) ↑(a n) < ε
  intro ε hε
  -- ε : ℝ
  -- hε : ε > 0
  -- ⊢ ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist ↑(a m) ↑(a n) < ε
  obtain ⟨δ, hδ0, hδε⟩ := exists_rat_btwn hε
  -- δ : ℚ
  -- hδ0 : 0 < ↑δ
  -- hδε : ↑δ < ε
  obtain ⟨N, hN⟩ := ha δ (by exact_mod_cast hδ0)
  -- N : ℕ
  -- hN : ∀ n ≥ N, ∀ m ≥ N, |a m - a n| < δ
  refine ⟨N, fun m hm n hn => ?_⟩
  -- m : ℕ
  -- hm : m ≥ N
  -- n : ℕ
  -- hn : n ≥ N
  -- ⊢ dist ↑(a m) ↑(a n) < ε
  rw [Real.dist_eq]
  -- ⊢ |↑(a m) - ↑(a n)| < ε
  exact lt_trans (by exact_mod_cast hN n hn m hm) hδε

lemma seqLim_of_tendsto
  {u : ℕ → ℝ}
  {L : ℝ}
  (hu : Filter.Tendsto u Filter.atTop (nhds L))
  : SeqLim u L :=
by
  intro ε hε
  -- ε : ℝ
  -- hε : ε > 0
  -- ⊢ ∃ k, ∀ n ≥ k, |u n - L| < ε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hu ε hε
  -- N : ℕ
  -- hN : ∀ n ≥ N, dist (u n) L < ε
  refine ⟨N, fun n hn => ?_⟩
  -- n : ℕ
  -- hn : n ≥ N
  -- ⊢ |u n - L| < ε
  rw [← Real.dist_eq]
  -- ⊢ dist (u n) L < ε
  exact hN n hn

theorem Conv_of_IsCauchy
  {a : ℕ → ℚ}
  (ha : IsCauchy a)
  : SeqConv (a ·) :=
by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_isCauchy ha)
  -- L : ℝ
  -- hL : Filter.Tendsto (fun n => ↑(a n)) Filter.atTop (nhds L)
  exact ⟨L, seqLim_of_tendsto hL⟩

noncomputable def Real_of_CauSeq
  {a : ℕ → ℚ}
  (ha : IsCauchy a)
  : ℝ :=
  Classical.choose (Conv_of_IsCauchy ha)

theorem SeqLim_of_Real_of_Cau
  {a : ℕ → ℚ}
  (ha : IsCauchy a)
  : SeqLim (a ·) (Real_of_CauSeq ha) :=
Classical.choose_spec (Conv_of_IsCauchy ha)
