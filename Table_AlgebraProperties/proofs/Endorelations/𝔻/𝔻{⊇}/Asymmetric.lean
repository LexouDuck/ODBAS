import data.set.basic

-- Define a set `D` as a subset of Type
variables {D : Type} [set D]

-- Define the superset relation as a function
def superset (a b : D) : Prop := a ⊇ b

-- Prove that the superset relation is not asymmetric
theorem superset_not_asymmetric (a b : D) :
  (a ⊇ b) ∧ (b ⊇ a) → a = b :=
begin
  -- Assume that `a ⊇ b` and `b ⊇ a`
  intro h,
  cases h with hab hba,
  -- Use the definition of the subset relation to show that `a = b`
  exact subset.antisymm hab hba,
end
