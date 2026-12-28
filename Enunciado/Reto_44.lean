import Mathlib.Tactic

variable (n : Nat)

def sumaImpares : Nat → Nat
  | 0 => 0
  | n + 1 => sumaImpares n + (2 * n + 1)

example : sumaImpares n = n ^ 2 := by
  sorry
