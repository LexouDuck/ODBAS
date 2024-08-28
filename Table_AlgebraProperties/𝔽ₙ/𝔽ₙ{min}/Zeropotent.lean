import Mathlib.Data.Nat.Basic

-- Define a lemma to prove the equality involving the min operation
lemma min_operation_eq (a b : ℕ) : 
  (min a a) = a ∧ (min a b) = (min b a) :=
begin
  split,
  -- Prove (min a a) = a
  exact Nat.min_self a,
  -- Prove (min a b) = (min b a)
  exact Nat.min_comm a b,
end

-- Define the equality involving min operation
lemma min_operation_proof (a b : ℕ) : 
  (min a a) = (min a a) ∧ (min a b) = (min b a) :=
begin
  -- Using the result from the previous lemma
  exact min_operation_eq a b,
end
