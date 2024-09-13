import data.set.basic

-- Define the set D as a set of type `α`
variables {α : Type} (D : set α)

-- Define the subset relation ⊆
def subset_relation (a b : α) : Prop :=
  a ∈ D → b ∈ D → a ⊆ b

-- Theorem: For all a, b in D, if a ⊆ b, then a ⊆ a (left-quasi-reflexivity)
theorem left_quasi_reflexive {a b : α} (h : subset_relation D a b) : subset_relation D a a :=
begin
  -- By definition of subset_relation, we need to show that if a ∈ D and a ∈ D, then a ⊆ a
  -- Note that a ⊆ a is always true by definition of subset
  -- Thus we can directly use the fact that a ⊆ a
  intros ha _,
  exact subset.refl a,
end
