-- Reto_21.lean
-- Las subsucesiones tienen el mismo límite que la sucesión.
-- Sevilla, 28-septiembre-2026
-- ---------------------------------------------------------------

-- ---------------------------------------------------------------
-- Una subsucesión se obtiene aplicando a la sucesión original una
-- función de extracción; es decir, una función φ : ℕ → ℕ
-- estrictamente creciente. Por ejemplo, la subsucesión
--    a₀, a₂, a₄, a₆, ...
-- se obtiene con la función de extracción φ definida por
-- φ(n) = 2n.
--
-- Las definiciones anteriores se formalizan en Lean 4 como:
--
--    -- φ es una función de extracción.
--    def IsExtraction (φ : ℕ → ℕ) :=
--      StrictMono φ
--
--    -- b es una subsucesión de a.
--    def Subseq (b a : ℕ → ℝ) :=
--      ∃ φ, IsExtraction φ ∧ b = a ∘ φ
--
--    -- L es el límite de a.
--    def SeqLim (a : ℕ → ℝ) (L : ℝ) :=
--      ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, |a n - L| < ε
--
-- El reto de esta semana consiste en demostrar en Lean 4 que toda
-- subsucesión de una sucesión convergente converge al mismo
-- límite que la sucesión. Para ello, completar la siguiente
-- teoría de Lean 4:
--    import Mathlib.Data.Real.Basic
--
--    variable {a b : ℕ → ℝ}
--    variable {L : ℝ}
--
--    def IsExtraction (φ : ℕ → ℕ):=
--      StrictMono φ
--
--    def Subseq (b a : ℕ → ℝ) :=
--      ∃ φ, IsExtraction φ ∧ b = a ∘ φ
--
--    def SeqLim (a : ℕ → ℝ) (L : ℝ) :=
--      ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, |a n - L| < ε
--
--    example
--      (hb : Subseq b a)
--      (hL : SeqLim a L)
--      : SeqLim b L :=
--    by sorry
-- ---------------------------------------------------------------

-- Demostración en lenguaje natural
-- ================================

-- Usaremos el siguiente lema: Si φ es una función de extracción,
-- entonces
--    ∀ n, n ≤ φ(n)
--
-- Por ser b una subsucesión de a, existe una función de
-- extracción φ tal que
--    b = a ∘ φ                                                (3)
--
-- Tenemos que demostrar que para cada ε > 0, existe un k ∈ ℕ tal
-- que
--     ∀ n ≥ k, |b(n) - L| < ε                                 (1)
--
-- Puesto que L es el límite de a, , existe un k ∈ ℕ tal
-- que
--     ∀ n ≥ k, |a(n) - L| < ε                                 (2)
--
-- Veamos que k verifica (1). Para ello, sea n ≥ k. Entonces,
--    φ(n) ≥ k                                                 (4)
-- ya que
--    φ(n) ≥ n    [por el Lema]
--         ≥ k
-- Luego,
--    |b(n) - L| = |(a ∘ φ )(n) - L|    [por (3)]
--               = |a(φ(n)) - L|
--               < ε                    [por (2) y (4)]

-- Demostraciones con Lean4
-- ========================

import Mathlib.Basic.Real.Basic

def SeqLim (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, |a n - L| < ε

def IsExtraction (φ : ℕ → ℕ) : Prop :=
  StrictMono φ

def Subseq {X : Type*} [LE X] (v u : ℕ → X) : Prop :=
  ∃ φ, IsExtraction φ ∧ v = u ∘ φ

variable {a b : ℕ → ℝ}
variable {L : ℝ}

-- 1ª demostración
-- ===============

example
  (hb : Subseq b a)
  (hL : SeqLim a L)
  : SeqLim b L :=
by
  obtain ⟨φ, hφ, hφ'⟩ := hb
  -- φ : ℕ → ℕ
  -- hφ : IsExtraction φ
  -- hφ' : b = a ∘ φ
  intros ε hε
  -- ε : ℝ
  -- hε : ε > 0
  -- ⊢ ∃ k, ∀ n ≥ k, |b n - L| < ε
  obtain ⟨k, hk⟩ := hL ε hε
  -- k : ℕ
  -- hk : ∀ n ≥ k, |a n - L| < ε
  use k
  -- ⊢ ∀ n ≥ k, |b n - L| < ε
  intros n hn
  -- n : ℕ
  -- hn : n ≥ k
  -- ⊢ |b n - L| < ε
  have h1 : φ n ≥ k :=
    calc φ n
         ≥ n := StrictMono.le_apply hφ
       _ ≥ k := hn
  calc |b n - L|
       = |(a ∘ φ ) n  - L| := by rw [hφ']
     _ = |a (φ n) - L|     := rfl
     _ < ε                 := hk (φ n) h1

-- 2ª demostración
-- ===============

example
  (hb : Subseq b a)
  (hL : SeqLim a L)
  : SeqLim b L :=
by
  obtain ⟨φ, hφ, rfl⟩ := hb
  -- φ : ℕ → ℕ
  -- hφ : IsExtraction φ
  -- ⊢ SeqLim (a ∘ φ) L
  intros ε hε
  -- ε : ℝ
  -- hε : ε > 0
  -- ⊢ ∃ k, ∀ n ≥ k, |(a ∘ φ) n - L| < ε
  obtain ⟨k, hk⟩ := hL ε hε
  -- k : ℕ
  -- hk : ∀ n ≥ k, |a n - L| < ε
  use k
  -- ⊢ ∀ n ≥ k, |(a ∘ φ) n - L| < ε
  intros n hn
  -- n : ℕ
  -- hn : n ≥ k
  -- ⊢ |(a ∘ φ) n - L| < ε
  have h1 : φ n ≥ k :=
    calc φ n
         ≥ n := hφ.le_apply
       _ ≥ k := hn
  calc |(a ∘ φ) n  - L|
     _ = |a (φ n) - L|     := rfl
     _ < ε                 := hk (φ n) h1

-- 3ª demostración
-- ===============

example
  (hb : Subseq b a)
  (hL : SeqLim a L)
  : SeqLim b L :=
by
  obtain ⟨φ, hφ, rfl⟩ := hb
  -- φ : ℕ → ℕ
  -- hφ : IsExtraction φ
  -- ⊢ SeqLim (a ∘ φ) L
  intros ε hε
  -- ε : ℝ
  -- hε : ε > 0
  -- ⊢ ∃ k, ∀ n ≥ k, |(a ∘ φ) n - L| < ε
  obtain ⟨k, hk⟩ := hL ε hε
  -- k : ℕ
  -- hk : ∀ n ≥ k, |a n - L| < ε
  use k
  -- ⊢ ∀ n ≥ k, |(a ∘ φ) n - L| < ε
  intros n hn
  -- n : ℕ
  -- hn : n ≥ k
  -- ⊢ |(a ∘ φ) n - L| < ε
  apply hk
  -- ⊢ φ n ≥ k
  apply le_trans hn
  -- ⊢ n ≤ φ n
  exact hφ.le_apply

-- 4ª demostración
-- ===============

theorem seqLim_of_subseq
  (hb : Subseq b a)
  (hL : SeqLim a L)
  : SeqLim b L :=
by
  obtain ⟨φ, hφ, rfl⟩ := hb
  -- φ : ℕ → ℕ
  -- hφ : IsExtraction φ
  -- ⊢ SeqLim (a ∘ φ) L
  intros ε hε
  -- ε : ℝ
  -- hε : ε > 0
  -- ⊢ ∃ k, ∀ n ≥ k, |(a ∘ φ) n - L| < ε
  obtain ⟨k, hk⟩ := hL ε hε
  -- k : ℕ
  -- hk : ∀ n ≥ k, |a n - L| < ε
  exact ⟨k, fun n hn ↦ hk (φ n) (le_trans hn hφ.le_apply)⟩
