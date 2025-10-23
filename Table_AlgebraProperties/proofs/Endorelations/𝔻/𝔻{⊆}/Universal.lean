import Mathlib.SetTheory

-- Define the type `D` (which will be our set)
variable {D : Type} [Preorder D]

-- Define the subset relation on `D`
def subset (a b : D) : Prop :=
  a ≤ b

-- Prove that the subset relation is reflexive
theorem subset_reflexive (a : D) : subset a a :=
begin
  -- By definition of subset, we have `a ≤ a`
  exact le_refl a,
end
