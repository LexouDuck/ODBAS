import Mathlib.Data.Set.Basic

-- Define the property and prove it
open Set

-- Let `S` be a type
variables {S : Type*} (a b : Set S)

-- Define the quasi-reflexive property
theorem quasiReflexiveProperty (H : a ⊆ b) : a ⊆ a ∧ b ⊆ b := by
  -- We use the fact that every set is a subset of itself
  constructor
  { exact Subset.refl a }
  { exact Subset.refl b }

end
