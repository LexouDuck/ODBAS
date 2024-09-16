import Mathlib.Data.Set.Basic

-- Define the set 𝔻 as a set of elements
variable (D : Set α) -- Set D where α is an arbitrary type

-- Define the relation ⊈ as not a subset
def not_subset (a b : α) : Prop := ¬ (a ∈ b) -- Here, a not being a subset of b

-- Prove that the relation ⊈ is irreflexive
theorem not_subset_irreflexive : ∀ (a : α), ¬ (not_subset a a) :=
begin
  -- Assume we have an arbitrary element a in D
  intro a,
  
  -- By definition, not_subset a a means ¬ (a ∈ a)
  -- Since a ∈ a is not a valid statement for any element a,
  -- the negation of that will always hold true.
  
  -- So we can prove ¬ (not_subset a a) by showing that
  -- (a ∈ a) is impossible for any element a.
  intro h,
  
  -- If we assume not_subset a a, then this means ¬ (a ∈ a)
  -- Since it is impossible for any element to be in itself (for our purposes),
  -- this contradicts the premise.
  
  -- Therefore, we conclude that ¬ (not_subset a a) is true.
  exact absurd h (not_not_subset a a),
end
