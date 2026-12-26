import data.set.basic

open set

-- Define a set S
variables {S : Type} [decidable_eq S]

-- Define an endorelation on S
def endorelation := S → S → Prop

-- Define an example relation
def example_relation (a b : S) : Prop :=
  a = b

-- Define the property of left-quasi-reflexivity
def left_quasi_reflexive (R : endorelation) : Prop :=
  ∀ (a b : S), R a b → R a a

-- Check if example_relation is left-quasi-reflexive
example : left_quasi_reflexive example_relation :=
begin
  intros a b h,
  -- Here, if a = b, then a = a which is always true
  exact h,
end
