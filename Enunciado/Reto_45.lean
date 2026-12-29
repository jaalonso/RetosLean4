import Mathlib.Tactic

def sumaPotenciasDeDosMasUno : Nat → Nat
  | 0 => 2
  | n + 1 => sumaPotenciasDeDosMasUno n + 2 ^ (n + 1)

variable (n : Nat)

example : sumaPotenciasDeDosMasUno n = 2 ^ (n + 1) :=
by sorry
