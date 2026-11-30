import Mathlib.Basic.Real.Basic

open Function

def IsExtraction (φ : ℕ → ℕ) : Prop :=
  StrictMono φ

variable (P : ℕ → Prop)

example
  (h : ∀ N, ∃ n > N, P n)
  : ∃ φ : ℕ → ℕ, IsExtraction φ ∧ ∀ n, P (φ n) :=
by sorry
