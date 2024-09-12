import Mathlib.Data.Set.Basic

-- Define the set S
variables {S : Type} [DecidableEq S]

-- Define the relation ⊅
def not_subset (A B : Set S) : Prop :=
  ¬ (A ⊆ B)

-- Define the specific relation on S
def relation_D (S : Type) : Set (Set S × Set S) :=
  { p | not_subset p.1 p.2 }

-- Show that for the relation ⊅, (A, B) ∈ relation_D S if and only if A ⊅ B
theorem relation_D_property (A B : Set S) :
  (A, B) ∈ relation_D S ↔ A ⊅ B :=
begin
  -- By definition of relation_D
  simp [relation_D, not_subset],
end
