import Mathlib.Data.Nat.Basic

-- Define the maximum operation using the built-in Nat.max
def max_operation (a b : ℕ) : ℕ := Nat.max a b

-- Example showing that max_operation correctly computes the maximum
example (a b : ℕ) : max_operation a b = Nat.max a b :=
  rfl -- `rfl` denotes reflexivity, confirming that the definition is correct

-- Prove that for any natural numbers a and b, there exists c such that max_operation a b = c
example (a b : ℕ) : ∃ c, max_operation a b = c :=
  ⟨Nat.max a b, rfl⟩
