import data.set.basic

-- Define the transitivity of the superset relation
lemma superset_transitivity {α : Type*} {D : Set (Set α)}
  (a b c : Set α) (h1 : a ⊇ b) (h2 : b ⊇ c) : a ⊇ c :=
begin
  -- Apply the definition of the superset relation
  exact set.subset.trans h1 h2,
end
