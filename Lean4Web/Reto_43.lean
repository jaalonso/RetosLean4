-- Reto_43.lean
-- Teorema de Bolzano-Weierstrass: Toda sucesión acotada tiene una
--   subsucesión de Cauchy.
-- José A. Alonso Jiménez <https://jaalonso.github.io>
-- Sevilla, 23-noviembre-2026
-- ---------------------------------------------------------------

-- ---------------------------------------------------------------
-- Demostrar el teorema de Bolzano-Weierstrass: Toda sucesión
-- acotada tiene una subsucesión de Cauchy.
-- ---------------------------------------------------------------

-- Demostración en lenguaje natural
-- ================================

-- Sea a una sucesión acotada. Entonces, existe M > 0 tal que
--    ∀ n, |a(n)| ≤ M.
-- En particular,
--    ∀ n, -M ≤ a(n) ≤ M.                                       (1)
--
-- Se usarán los siguientes lemas demostrados en retos anteriores:
-- + L1 (en el Reto 37): Si una sucesión es creciente (en sentido
--   amplio) y está acotada superiormente, entonces es de Cauchy.
-- + L2 (en el Reto 39): Si una sucesión es decreciente (en sentido
--   amplio) y está acotada inferiormente, entonces es de Cauchy.
-- + L3 (en el Reto 41): Si a no tiene infinitos picos, entonces a
--   tiene una subsucesión creciente.
-- + L4 (en el Reto 42): Si a tiene infinitos picos, entonces a
--   tiene una subsucesión decreciente.
--
-- Previamente, se prueba que toda subsucesión de a está acotada por
-- -M y M; es decir, que
--    Si b es una subsucesión de a, entonces
--    ∀ n, -M ≤ b(n) ≤ M.                                       (2)
-- En efecto, como b es subsucesión de a, existe una función de
-- extracción φ tal que
--    b = a ∘ φ.
-- Sea n ∈ ℕ. Entonces, b(n) = a(φ(n)) y, por (1),
--    -M ≤ a(φ(n)) ≤ M.
-- Por tanto, -M ≤ b(n) ≤ M.
--
-- Se distinguen dos casos según que a tenga infinitos picos o no.
--
-- Caso 1: Supongamos que a tiene infinitos picos.
-- Por el lema L4, existe una subsucesión b de a que es
-- decreciente. Por (2), -M es una cota inferior de b. Por tanto,
-- por el lema L2, b es de Cauchy.
--
-- Caso 2: Supongamos que a no tiene infinitos picos.
-- Por el lema L3, existe una subsucesión b de a que es creciente.
-- Por (2), M es una cota superior de b. Por tanto, por el lema L1,
-- b es de Cauchy.
--
-- En ambos casos, a tiene una subsucesión de Cauchy.

-- Demostraciones en Lean 4
-- ========================

import Mathlib.Tactic

def SeqBdd {X : Type*} [Ring X] [LinearOrder X] [IsStrictOrderedRing X] (a : ℕ → X) : Prop :=
  ∃ M > 0, ∀ n, |a n| ≤ M

def IsCauchy {X : Type*} [AddGroup X] [Lattice X] (a : ℕ → X) : Prop :=
  ∀ (ε : X), 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, |a m - a n| < ε

def IsExtraction (φ : ℕ → ℕ) : Prop :=
  StrictMono φ

def Subseq {X : Type*} [LE X] (v u : ℕ → X) : Prop :=
  ∃ φ, IsExtraction φ ∧ v = u ∘ φ

def SeqBddAbove {X : Type*} [LE X] (a : ℕ → X) : Prop :=
  ∃ M : X, ∀ n, a n ≤ M

def SeqBddBelow {X : Type*} [LE X] (a : ℕ → X) : Prop :=
  ∃ M : X, ∀ n, M ≤ a n

def IsAPeak {X : Type*} [LinearOrder X] (a : ℕ → X) (n : ℕ) : Prop :=
  ∀ m > n, a m ≤ a n

def HasInfinitePeaks {X : Type*} [LinearOrder X] (a : ℕ → X) : Prop :=
  ∀ k, ∃ n > k, IsAPeak a n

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

-- Lema del reto 39
-- ================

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

-- Lema del reto 32
-- ================

theorem isExtraction_of_lt_succ
  (φ : ℕ → ℕ)
  (hφ : ∀ n, φ n < φ (n + 1))
  : IsExtraction φ :=
strictMono_nat_of_lt_succ hφ

-- Lema del reto 33
-- ================

theorem isExtraction_of_Iterate
  (φ : ℕ → ℕ)
  (hφ : ∀ n, n < φ n)
  (n₀ : ℕ)
  : IsExtraction (fun n ↦ φ^[n] n₀) :=
by
  apply isExtraction_of_lt_succ
  -- ⊢ ∀ (n : ℕ), φ^[n] n₀ < φ^[n + 1] n₀
  intro n
  -- n : ℕ
  -- ⊢ φ^[n] n₀ < φ^[n + 1] n₀
  simpa [Function.iterate_succ_apply'] using hφ (φ^[n] n₀)

-- Lema del reto 41
-- ================

theorem MonotoneSubseq_of_NotHasInfinitePeaks
  {X : Type*} [LinearOrder X]
  {a : ℕ → X}
  (ha : ¬ HasInfinitePeaks a)
  : ∃ b, Subseq b a ∧ Monotone b :=
by
  unfold HasInfinitePeaks at ha
  -- ha : ¬∀ (k : ℕ), ∃ n > k, IsAPeak a n
  push Not at ha
  -- ha : ∃ k, ∀ n > k, ¬IsAPeak a n
  obtain ⟨k, hk⟩ := ha
  -- hk : ∀ n > k, ¬IsAPeak a n
  unfold IsAPeak at hk
  -- hk : ∀ n > k, ¬∀ m > n, a m ≤ a n
  push Not at hk
  -- hk : ∀ n > k, ∃ m > n, a n < a m
  choose! τ τ_gt hτ using hk
  -- τ : ℕ → ℕ
  -- τ_gt : ∀ n > k, τ n > n
  -- hτ : ∀ n > k, a n < a (τ n)
  set ρ : ℕ → ℕ := fun n => if n ≤ k
                            then n + 1
                            else τ n
  have ρ_gt : ∀ n, n < ρ n := by
    intro n
    -- n : ℕ
    -- ⊢ n < ρ n
    by_cases hn : n ≤ k
    · -- hn : n ≤ k
      -- ⊢ n < ρ n
      have h : ρ n = n + 1 := ite_eq_left hn
      rw [h]
      -- ⊢ n < n + 1
      exact Nat.lt_succ_self n
    · -- hn : ¬n ≤ k
      -- ⊢ n < ρ n
      have h : ρ n = τ n := ite_eq_right hn
      rw [h]
      -- ⊢ n < τ n
      exact τ_gt n (not_le.mp hn)
  set σ : ℕ → ℕ := fun n ↦ ρ^[n] (k+1)
  have σ_eq : ∀ n, σ n = ρ^[n] (k+1) := fun n => rfl
  have hσ : ∀ n, k < σ n := by
    intro n
    -- n : ℕ
    -- ⊢ k < σ n
    induction n with
    | zero =>
      -- ⊢ k < σ 0
      calc k
           < k + 1           := by norm_num
         _ = ρ^[0] (k + 1)   := by norm_num
         _ = σ 0             := (σ_eq 0).symm
    | succ n hn =>
      -- hn : k < σ n
      -- ⊢ k < σ (n + 1)
      calc k
           < σ n             := hn
         _ < ρ (σ n)         := ρ_gt (σ n)
         _ = ρ (ρ^[n] (k+1)) := by rw [σ_eq n]
         _ = ρ^[n+1] (k+1)   := by rw [Function.iterate_succ_apply']
         _ = σ (n+1)         := (σ_eq (n+1)).symm
  set b := a ∘ σ with hb
  use b
  -- ⊢ Subseq b a ∧ Monotone b
  constructor
  · -- ⊢ Subseq b a
    use σ
    -- ⊢ IsExtraction σ ∧ b = a ∘ σ
    constructor
    · -- ⊢ IsExtraction σ
      exact isExtraction_of_Iterate ρ ρ_gt (k+1)
    · -- ⊢ b = a ∘ σ
      exact hb
  · -- ⊢ Monotone b
    apply monotone_nat_of_le_succ
    -- ⊢ ∀ (n : ℕ), b n ≤ b (n + 1)
    intro n
    -- n : ℕ
    -- ⊢ b n ≤ b (n + 1)
    have h1 : k < ρ^[n] (k+1) := by
      calc k
           < σ n          := hσ n
         _ = ρ^[n] (k+1)  := σ_eq n
    have h2 : ρ (ρ^[n] (k+1)) = τ (ρ^[n] (k+1)) :=
      ite_eq_right (not_le.mpr h1)
    calc b n
         = (a ∘ σ) n           := by rw [hb]
       _ = a (σ n)             := Function.comp_apply
       _ = a (ρ^[n] (k+1))     := by rw [σ_eq n]
       _ ≤ a (τ (ρ^[n] (k+1))) := le_of_lt (hτ _ h1)
       _ = a (ρ (ρ^[n] (k+1))) := by rw [h2]
       _ = a (ρ^[n+1] (k+1))   := by rw [Function.iterate_succ_apply']
       _ = a (σ (n+1))         := by rw [σ_eq (n+1)]
       _ = (a ∘ σ) (n+1)       := Function.comp_apply
       _ = b (n+1)             := by rw [hb]

-- Lema del reto 42
-- ================

theorem AntitoneSubseq_of_HasInfinitePeaks
  {X : Type*} [LinearOrder X]
  {a : ℕ → X}
  (ha : HasInfinitePeaks a)
  : ∃ b, Subseq b a ∧ Antitone b :=
by
  unfold HasInfinitePeaks at ha
  -- ha : ∀ (k : ℕ), ∃ n > k, IsAPeak a n
  choose! τ τ_gt τ_peak using ha
  -- τ : ℕ → ℕ
  -- τ_gt : ∀ k, τ k > k
  -- τ_peak : ∀ k, IsAPeak a (τ k)
  set σ : ℕ → ℕ := fun n ↦ τ^[n+1] 0
  have σ_succ : ∀ n, σ (n+1) = τ (σ n) :=
    fun n => Function.iterate_succ_apply' τ (n+1) 0
  have σ_peak : ∀ n, IsAPeak a (σ n) := by
    intro n
    -- ⊢ IsAPeak a (σ n)
    cases n with
    | zero =>
      -- ⊢ IsAPeak a (σ 0)
      exact τ_peak 0
    | succ n =>
      -- n : ℕ
      -- ⊢ IsAPeak a (σ (n + 1))
      rw [σ_succ]
      -- ⊢ IsAPeak a (τ (σ n))
      exact τ_peak (σ n)
  have σ_mono : IsExtraction σ := by
    apply strictMono_nat_of_lt_succ
    -- ⊢ ∀ (n : ℕ), σ n < σ (n + 1)
    intro n
    -- n : ℕ
    -- ⊢ σ n < σ (n + 1)
    rw [σ_succ]
    -- ⊢ σ n < τ (σ n)
    exact τ_gt (σ n)
  refine ⟨a ∘ σ, ⟨σ, σ_mono, rfl⟩, ?_⟩
  -- ⊢ Antitone (a ∘ σ)
  apply antitone_nat_of_succ_le
  -- ⊢ ∀ (n : ℕ), (a ∘ σ) (n + 1) ≤ (a ∘ σ) n
  intro n
  -- n : ℕ
  -- ⊢ (a ∘ σ) (n + 1) ≤ (a ∘ σ) n
  exact σ_peak n (σ (n+1)) (σ_mono (Nat.lt_succ_self n))

-- 1ª demostración
-- ===============

example
  (ha : SeqBdd a)
  : ∃ b, Subseq b a ∧ IsCauchy b :=
by
  obtain ⟨M, -, hM⟩ := ha
  -- M : X
  -- hM : ∀ (n : ℕ), |a n| ≤ M
  by_cases hPeaks : HasInfinitePeaks a
  · -- hPeaks : HasInfinitePeaks a
    obtain ⟨b, hb1, hb2⟩ := AntitoneSubseq_of_HasInfinitePeaks hPeaks
    -- b : ℕ → X
    -- hb1 : Subseq b a
    -- hb2 : Antitone b
    use b
    -- ⊢ Subseq b a ∧ IsCauchy b
    constructor
    · -- ⊢ Subseq b a
      exact hb1
    · -- ⊢ IsCauchy b
      apply IsCauchy_of_Antitone_of_SeqBddBelow hb2
      -- ⊢ SeqBddBelow b
      use -M
      -- ⊢ ∀ (n : ℕ), -M ≤ b n
      obtain ⟨φ, -, rfl⟩ := hb1
      -- φ : ℕ → ℕ
      -- hb2 : Antitone (a ∘ φ)
      -- ⊢ ∀ (n : ℕ), -M ≤ (a ∘ φ) n
      intro n
      -- n : ℕ
      -- ⊢ -M ≤ (a ∘ φ) n
      exact (abs_le.1 (hM (φ n))).1
  · -- hPeaks : ¬HasInfinitePeaks a
    obtain ⟨b, hb1, hb2⟩ := MonotoneSubseq_of_NotHasInfinitePeaks hPeaks
    -- b : ℕ → X
    -- hb1 : Subseq b a
    -- hb2 : Monotone b
    use b
    -- ⊢ Subseq b a ∧ IsCauchy b
    constructor
    · -- ⊢ Subseq b a
      exact hb1
    · -- ⊢ IsCauchy b
      apply IsCauchy_of_Monotone_of_SeqBddAbove hb2
      -- ⊢ SeqBddAbove b
      use M
      -- ⊢ ∀ (n : ℕ), b n ≤ M
      obtain ⟨φ, -, rfl⟩ := hb1
      -- φ : ℕ → ℕ
      -- hb2 : Monotone (a ∘ φ)
      -- ⊢ ∀ (n : ℕ), (a ∘ φ) n ≤ M
      intro n
      -- n : ℕ
      -- ⊢ (a ∘ φ) n ≤ M
      exact (abs_le.1 (hM (φ n))).2

-- 2ª demostración
-- ===============

example
  (ha : SeqBdd a)
  : ∃ b, Subseq b a ∧ IsCauchy b :=
by
  obtain ⟨M, -, hM⟩ := ha
  -- M : X
  -- hM : ∀ (n : ℕ), |a n| ≤ M
  by_cases hPeaks : HasInfinitePeaks a
  · -- hPeaks : HasInfinitePeaks a
    obtain ⟨b, hb1, hb2⟩ := AntitoneSubseq_of_HasInfinitePeaks hPeaks
    -- b : ℕ → X
    -- hb1 : Subseq b a
    -- hb2 : Antitone b
    refine ⟨b, hb1, IsCauchy_of_Antitone_of_SeqBddBelow hb2 ⟨-M, ?_⟩⟩
    -- ⊢ ∀ (n : ℕ), -M ≤ b n
    obtain ⟨φ, -, rfl⟩ := hb1
    -- φ : ℕ → ℕ
    -- hb2 : Antitone (a ∘ φ)
    -- ⊢ ∀ (n : ℕ), -M ≤ (a ∘ φ) n
    exact fun n => (abs_le.1 (hM (φ n))).1
  · -- hPeaks : ¬HasInfinitePeaks a
    obtain ⟨b, hb1, hb2⟩ := MonotoneSubseq_of_NotHasInfinitePeaks hPeaks
    -- b : ℕ → X
    -- hb1 : Subseq b a
    -- hb2 : Monotone b
    refine ⟨b, hb1, IsCauchy_of_Monotone_of_SeqBddAbove hb2 ⟨M, ?_⟩⟩
    -- ⊢ ∀ (n : ℕ), b n ≤ M
    obtain ⟨φ, -, rfl⟩ := hb1
    -- φ : ℕ → ℕ
    -- hb2 : Monotone (a ∘ φ)
    -- ⊢ ∀ (n : ℕ), (a ∘ φ) n ≤ M
    exact fun n => (abs_le.1 (hM (φ n))).2

-- 3ª demostración
-- ===============

example
  (ha : SeqBdd a)
  : ∃ b, Subseq b a ∧ IsCauchy b :=
by
  obtain ⟨M, -, hM⟩ := ha
  -- M : X
  -- hM : ∀ (n : ℕ), |a n| ≤ M
  have h1 : ∀ b, Subseq b a → ∀ n, -M ≤ b n ∧ b n ≤ M := by
    rintro b ⟨φ, -, rfl⟩ n
    -- φ : ℕ → ℕ
    -- n : ℕ
    -- ⊢ -M ≤ (a ∘ φ) n ∧ (a ∘ φ) n ≤ M
    exact abs_le.1 (hM (φ n))
  by_cases hPeaks : HasInfinitePeaks a
  · -- hPeaks : HasInfinitePeaks a
    obtain ⟨b, hb1, hb2⟩ := AntitoneSubseq_of_HasInfinitePeaks hPeaks
    -- b : ℕ → X
    -- hb1 : Subseq b a
    -- hb2 : Antitone b
    exact ⟨b, hb1, IsCauchy_of_Antitone_of_SeqBddBelow hb2
      ⟨-M, fun n => (h1 b hb1 n).1⟩⟩
  · -- hPeaks : ¬HasInfinitePeaks a
    obtain ⟨b, hb1, hb2⟩ := MonotoneSubseq_of_NotHasInfinitePeaks hPeaks
    -- b : ℕ → X
    -- hb1 : Subseq b a
    -- hb2 : Monotone b
    exact ⟨b, hb1, IsCauchy_of_Monotone_of_SeqBddAbove hb2
      ⟨M, fun n => (h1 b hb1 n).2⟩⟩
