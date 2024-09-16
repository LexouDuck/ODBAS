import Mathlib.Set

-- Assume a set type ℕ for simplicity
variable {S : Type} [Setoid S] (a b c : S)

-- Define a relation for subset
def subset_relation (a b : S) : Prop := a ⊆ b

-- Proof that subset relation is not symmetric
theorem subset_relation_not_symmetric (a b : S) (h : a ⊆ b) : ¬ (b ⊆ a) :=
begin
  -- Suppose for contradiction that b ⊆ a
  intro h' : b ⊆ a,
  -- Since a ⊆ b and b ⊆ a, it must be that a = b
  exact (subset.antisymm h h'),
end
