import data.set.basic

-- Define a set `D` as a type (e.g., `Set α`) and `superset` relation
variables {α : Type} (D : set α)

-- Define the superset relation (superset or equal) as a binary relation
def superset (a b : α) : Prop := a ⊇ b

-- Show that the superset relation is reflexive on `D`
theorem superset_refl (a : α) : a ⊇ a :=
begin
  -- By definition of the superset relation, any set is a superset of itself
  exact subset.refl a,
end
