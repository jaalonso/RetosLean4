import Mathlib.Tactic

def IsCauchy {X : Type*} [AddGroup X] [Lattice X] (a : ℕ → X) : Prop :=
  ∀ (ε : X), 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, |a m - a n| < ε

variable {X : Type*} [AddCommGroup X] [Lattice X]
variable {a : ℕ → X}

example
  (ha : IsCauchy a)
  : IsCauchy (-a) :=
by sorry
