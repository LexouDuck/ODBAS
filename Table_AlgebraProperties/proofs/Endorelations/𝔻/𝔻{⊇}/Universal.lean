import Mathlib.Set

-- Define a set `D` which is of type `Set (Set α)`
def D : Set (Set α) := -- Specify the set `D` here

-- Define the superset relation on `D`
def superset (a b : Set α) : Prop := a ⊇ b

-- Reflexivity
theorem superset_refl (a : Set α) : superset a a :=
begin
  exact subset.refl a,
end

-- Transitivity
theorem superset_trans (a b c : Set α) (h1 : superset a b) (h2 : superset b c) : superset a c :=
begin
  exact subset.trans h1 h2,
end

-- Anti-symmetry
theorem superset_antisymm (a b : Set α) (h1 : superset a b) (h2 : superset b a) : a = b :=
begin
  exact subset.antisymm h1 h2,
end
