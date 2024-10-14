universe u

-- Assume 𝔻 is a set of type `Type u`
variables {𝔻 : Type u}

-- Define the relation `⊉`, where `a ⊉ b` means "a is not a proper superset of b"
def not_proper_superset (a b : Set 𝔻) : Prop :=
  ¬ (a ⊃ b) -- a is not a proper superset of b

-- Define the property ¬(a ⊉ b), which holds when a is not a proper superset of b
-- This implies that a is equal to or a subset of b
theorem not_proper_superset_property (a b : Set 𝔻) : ¬ not_proper_superset a b ↔ a ⊇ b :=
by
  unfold not_proper_superset
  split
  -- Proof for the forward direction: If ¬(¬(a ⊃ b)) holds, then a is a proper superset of b
  · intro h
    by_contra
    apply h
    exact h_1
  -- Proof for the backward direction: If a ⊇ b, then a is not a proper superset of b
  · intro h
    intro h1
    have h_subset := h1.left
    have h_neq := h1.right
    exact h_neq (Subset.antisymm h h_subset)
