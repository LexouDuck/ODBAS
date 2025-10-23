import Mathlib.Data.Set.Basic
import Mathlib.Logic.Basic

-- Define the set and relation
variable {D : Set α} (a b : α)

-- Define the relation `not subset` (a ⊈ b)
def not_subset (a b : α) : Prop :=
  ¬ (a ⊆ b)

-- Define the quasi-reflexivity property
def quasi_reflexive (r : α → α → Prop) : Prop :=
  ∀ (a b : α), r a b → r a a ∧ r b b

-- Prove that `not_subset` is quasi-reflexive
theorem not_subset_quasi_reflexive (D : Set α) : quasi_reflexive (not_subset D) :=
begin
  intros a b h,
  -- To show quasi-reflexivity, we need to show:
  -- (a ⊈ b) → (a ⊈ a) ∧ (b ⊈ b)
  
  -- Given `a ⊈ b`, we need to show `a ⊈ a` and `b ⊈ b`
  split,
  {
    -- Show that `a ⊈ a`
    by_contradiction h1,
    -- Assume `a ⊆ a` (which is always true)
    exact h1 (subset.refl a),
  },
  {
    -- Show that `b ⊈ b`
    by_contradiction h2,
    -- Assume `b ⊆ b` (which is always true)
    exact h2 (subset.refl b),
  }
end
