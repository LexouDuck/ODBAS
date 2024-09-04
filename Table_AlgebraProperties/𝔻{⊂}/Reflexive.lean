import Mathlib.Data.Set.Basic

-- Define the reflexivity proof
lemma subsetRelationReflexive (S : Set α) : ∀ a ∈ S, a ⊆ a := by
  intros a ha
  -- To prove a ⊆ a, we need to show that for all x, if x ∈ a, then x ∈ a.
  intros x hx
  -- By definition of ⊆, x ∈ a implies x ∈ a.
  exact hx
end
