import Mathlib.Init.Set

-- Define the proof
theorem quasi_reflexive_subset {S : Type} {a b : Set S} :
  a ⊆ b → (a ⊆ a ∧ b ⊆ b) :=
begin
  -- Assume a is a subset of b
  intro h,
  -- Split the goal into two parts: a ⊆ a and b ⊆ b
  split,
  -- The first part is trivially true because every set is a subset of itself
  exact Set.subset_refl a,
  -- The second part is also trivially true for the same reason
  exact Set.subset_refl b,
end
