import Mathlib.Tactic

variable (n : ℕ)

def suma : ℕ → ℕ
  | 0     => 0
  | n + 1 => suma n + (n+1)

example :
  2 * suma n = n * (n + 1) :=
by sorry
