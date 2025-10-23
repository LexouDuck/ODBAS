import Mathlib.Data.Nat.Basic -- Importing natural numbers basics from Mathlib

-- Define a lemma to show the equality involving min
lemma min_operation_example (a b : ℕ) : 
  (min b (min a a)) = (min a a) ↔ a ≤ b :=
begin
  -- Simplify min a a to a
  have min_a_a_eq_a : min a a = a,
  { rfl },
  
  -- Substitute min_a_a_eq_a into the equality
  rw min_a_a_eq_a,
  
  -- The left-hand side of the equivalence simplifies to min b a
  rw Nat.min_eq_left_iff,
  
  -- Show that this is equivalent to a ≤ b
  exact le_of_eq (Nat.min_eq_left_iff.mpr (le_refl a)),
end
