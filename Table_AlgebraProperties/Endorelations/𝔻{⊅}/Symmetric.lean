import Mathlib.Data.Set.Basic

-- Define a set D and a relation R on D
variable {D : Type} [DecidableEq D]

-- Define a relation R as equality
def R (a b : D) : Prop := a = b

-- Prove that R is symmetric
theorem R_symmetric (a b : D) : R a b → R b a :=
begin
  intro h,
  -- Since R is equality, it is symmetric by definition
  exact Eq.symm h,
end

-- Example usage
def test_symmetric_property : Prop :=
  ∀ (a b : D), R a b → R b a

end
