import Mathlib.Data.Set.Basic

-- Define the set theory context
open Set

-- Assume `S` is a type, and `A` is a set of elements of type `S`
variables {S : Type*} (A : Set S)

def subset (A B : Set S) := A ⊆ B

-- The property we want to prove: if `A ⊆ A`, then `A ⊆ A`
theorem leftQuasiReflexive (A : Set S) : A ⊆ A := by
  -- By definition, a set is always a subset of itself
  exact Subset.refl A

end
