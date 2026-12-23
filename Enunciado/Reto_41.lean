import Mathlib.Tactic

def IsExtraction (φ : ℕ → ℕ) : Prop :=
  StrictMono φ

def Subseq {X : Type*} [LE X] (v u : ℕ → X) : Prop :=
  ∃ φ, IsExtraction φ ∧ v = u ∘ φ

def IsAPeak {X : Type*} [LinearOrder X] (a : ℕ → X) (n : ℕ) : Prop :=
  ∀ m > n, a m ≤ a n

def HasInfinitePeaks {X : Type*} [LinearOrder X] (a : ℕ → X) : Prop :=
  ∀ k, ∃ n > k, IsAPeak a n

variable {X : Type*} [LinearOrder X]
variable {a : ℕ → X}

example
  {X : Type*} [LinearOrder X]
  {a : ℕ → X}
  (ha : ¬ HasInfinitePeaks a)
  : ∃ b, Subseq b a ∧ Monotone b :=
by sorry
