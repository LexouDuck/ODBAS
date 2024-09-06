import Mathlib.Data.Set.Basic

-- Open the set namespace for easier access to set operations
open Set

-- Define the antisymmetry property for the subset relation
example (α : Type*) (A B : Set α) : A ⊆ B ∧ B ⊆ A → A = B :=
begin
  -- Introduce the hypothesis that we have A ⊆ B and B ⊆ A
  intro h,
  -- Extract the subset relations from the conjunction
  cases h with hAB hBA,
  -- To show A = B, we use extensionality: we need to show that every element of A is in B, and every element of B is in A
  apply Set.ext,
  -- Introduce an arbitrary element x of α
  intro x,
  -- We need to show that x ∈ A ↔ x ∈ B
  split,
  -- Case 1: Show x ∈ A → x ∈ B
  { intro hxA,
    -- Since A ⊆ B, if x ∈ A, then x ∈ B
    exact hAB hxA },
  -- Case 2: Show x ∈ B → x ∈ A
  { intro hxB,
    -- Since B ⊆ A, if x ∈ B, then x ∈ A
    exact hBA hxB },
end
