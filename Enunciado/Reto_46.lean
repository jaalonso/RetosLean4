import Mathlib.Tactic

def factR : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factR n

def factI' : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => factI' n ((n + 1) * x)

def factI (n : Nat) : Nat :=
  factI' n 1

example
  (n : Nat)
  : factI n = factR n :=
by sorry
