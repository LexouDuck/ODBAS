import Mathlib.Set.Basic

-- The negation of a ⊆ b
theorem not_subset_of_not_exists_element {α : Type} (a b : Set α) :
  ¬ (a ⊆ b) ↔ ∃ x ∈ a, x ∉ b :=
by
  -- Split the equivalence into two implications
  constructor
  -- First direction: ¬(a ⊆ b) → ∃ x ∈ a, x ∉ b
  · intro h
    by_contra h1
    apply h
    intro x hx
    exact h1 ⟨x, hx⟩
  -- Second direction: (∃ x ∈ a, x ∉ b) → ¬(a ⊆ b)
  · rintro ⟨x, hx, hxb⟩
    intro h
    apply hxb
    exact h hx
end
