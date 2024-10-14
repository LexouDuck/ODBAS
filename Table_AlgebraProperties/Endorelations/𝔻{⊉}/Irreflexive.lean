import Mathlib.Data.Set.Basic

def D : Set (Set ℕ) := { s | s ⊆ {1, 2, 3} }  -- A sample definition: all subsets of {1, 2, 3}

-- Define the strict subset relation
def strictSubset (a b : Set ℕ) : Prop := a ⊆ b ∧ a ≠ b

-- Prove that the strict subset relation is irreflexive for the set D
theorem strict_subset_irreflexive : ∀ (a : Set ℕ), a ∈ D → ¬strictSubset a a :=
begin
  intros a ha,
  -- Show that it's impossible for a to be a strict subset of itself
  unfold strictSubset,
  -- The left side is a ⊆ a, which is true, but the right side is a ≠ a, which is a contradiction
  exact ha,
end
