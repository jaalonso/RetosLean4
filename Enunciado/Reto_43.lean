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

example
  (ha : SeqBdd a)
  : ∃ b, Subseq b a ∧ IsCauchy b :=
by sorry
