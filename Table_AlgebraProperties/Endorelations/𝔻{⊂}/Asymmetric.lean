
import data.set.basic

universe u

-- Define a set S of subsets of some type (ℝ is Type u)
variables {α : Type u} (S : set (set α))

-- Define the proper superset relation between sets a and b (a ⊃ b means a is a proper superset of b)
def proper_superset (a b : set α) : Prop := a ⊂ b

-- Define asymmetry for a relation R
def asymmetric {α : Type u} (R : α → α → Prop) : Prop :=
  ∀ ⦃a b : α⦄, R a b → ¬ R b a

theorem proper_superset_asymmetric : asymmetric (@proper_superset α) :=
begin
  -- Assume we have two sets a and b such that a ⊂ b
  intros a b h₁ h₂,
  -- By definition, if a ⊂ b and b ⊂ a, then a = b, but proper superset requires strict inequality
  -- Contradiction
  exact set.ssubset_irrefl _ h₂,
end
