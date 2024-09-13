import Mathlib.SetTheory

-- Define the set D as a finite set of integers
def D : Set ℕ := {1, 2, 3}

-- Define the superset relation
def superset (a b : Set ℕ) : Prop :=
  a ⊇ b

-- The superset relation ⊇ is reflexive
theorem superset_reflexive (a : Set ℕ) : a ⊇ a :=
begin
  -- By definition, every set is a superset of itself
  exact subset.refl a,
end

-- Define an endorelation on the set D
def example_endorelation (a b : ℕ) : Prop :=
  a ≠ b

-- Show that example_endorelation is irreflexive
theorem example_endorelation_irreflexive (a : ℕ) : ¬(example_endorelation a a) :=
begin
  -- By definition, example_endorelation is a ≠ b
  -- Thus, example_endorelation a a is ¬(a ≠ a)
  -- And a ≠ a is false for any a
  exact ne_self a,
end
