import Mathlib.Data.Nat.Basic
import Mathlib.Data.Set.Basic

-- Define the minimum operation
def min_op (a b : ℕ) : ℕ := Nat.min a b

-- Define the property that we want to prove
theorem exists_min_element (S : Set ℕ) (a : ℕ) (h : ∃ (z ∈ S), z ≤ a) : 
  ∃ (z ∈ S), min_op a z = z ∧ min_op z a = z :=
begin
  -- Extract the witness and proof of the existential statement
  cases h with z hz,
  -- We need to prove that `min_op a z = z` and `min_op z a = z`
  use [z, hz.1],
  split,
  -- Prove `min_op a z = z`
  exact Nat.min_eq_left (le_of_not_gt (not_lt_of_le (hz.2))),
  -- Prove `min_op z a = z`
  exact Nat.min_eq_left (le_of_not_gt (not_lt_of_le (hz.2))),
end
