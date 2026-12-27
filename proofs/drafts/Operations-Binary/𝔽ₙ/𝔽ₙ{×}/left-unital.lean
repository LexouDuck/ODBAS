import Mathlib.GroupTheory.GroupBasic

variables {G : Type*} [Group G]

-- Let's prove that the identity element in a group is unique.
theorem unique_identity_element (e e' : G)
  (h₁ : ∀ a : G, e * a = a) (h₂ : ∀ a : G, e' * a = a) : e = e' :=
begin
  -- By the definition of identity element, e * e' should be e'
  calc
    e * e' = e * (e' * e) : by rw [h₂ e]
    ...    = e * e : by rw [h₁ e']
    ...    = e' : by rw [h₁ e],
end
