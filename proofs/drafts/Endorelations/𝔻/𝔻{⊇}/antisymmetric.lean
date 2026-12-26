import data.set.basic

-- Define the type 𝔻 and the superset relation ⊇
variables {D : Type} [setoid D] (⊇ : D → D → Prop)

-- Define the superset relation
def superset (a b : D) : Prop :=
  a ⊇ b

-- Prove antisymmetry for the superset relation
theorem antisymmetry_superset (a b : D) :
  (superset a b) → (superset b a) → a = b :=
begin
  -- Assume the superset relations
  intros hab hba,
  -- Show that if a ⊇ b and b ⊇ a, then a = b
  apply set.eq_of_subset_of_subset,
  -- Prove that a ⊆ b
  exact hab,
  -- Prove that b ⊆ a
  exact hba,
end
