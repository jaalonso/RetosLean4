import Mathlib.Tactic

def IsCauchy {X : Type*} [AddGroup X] [Lattice X] (a : ℕ → X) : Prop :=
  ∀ (ε : X), 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, |a m - a n| < ε

def SeqBddBelow {X : Type*} [LE X] (a : ℕ → X) : Prop :=
  ∃ M : X, ∀ n, M ≤ a n

variable {X : Type*} [Field X]
                     [LinearOrder X]
                     [IsStrictOrderedRing X]
                     [Archimedean X]
variable {a : ℕ → X}

example
  (ha1 : Antitone a)
  (ha2 : SeqBddBelow a)
  : IsCauchy a :=
by sorry
