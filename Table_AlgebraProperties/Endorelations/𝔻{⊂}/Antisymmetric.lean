import data.set.basic

universe u

-- Define a set of subsets of some type (ℝ is Type u)
variables {α : Type u} (S : set (set α))

-- Define a proper superset relation between sets a and b
def proper_superset (a b : set α) : Prop := a ⊃ b

-- Define the antisymmetric property for an endorelation
def antisymmetric {α : Type u} (R : α → α → Prop) : Prop :=
  ∀ ⦃a b : α⦄, R a b → R b a → a = b

-- The proper superset relation is not antisymmetric if there exist sets a and b such that
-- a ⊃ b and b ⊃ a (which is false for proper supersets).
example : ¬ antisymmetric (@proper_superset α) :=
begin
  -- Assume antisymmetry holds
  intro h,
  -- Choose two distinct sets a and b
  let a := {1, 2, 3} : set ℕ,
  let b := {1, 2} : set ℕ,
  -- By definition, a ⊃ b means a is a proper superset of b
  have h1 : proper_superset a b := set.ssubset_def.mpr ⟨set.subset_univ b, set.not_subset.mpr ⟨3, set.mem_of_mem_of_subset (set.mem_insert_of_mem 1 (set.mem_insert 2 b)) (set.subset_univ b)⟩⟩,
  -- By definition, b ⊃ a is false, as it would mean b is a proper superset of a
  have h2 : ¬ proper_superset b a := not_exists.mpr (λ h, h1 ⟨set.subset_univ b, set.not_subset.mpr ⟨1, set.mem_of_mem_of_subset (set.mem_insert_of_mem 2 (set.mem_insert 1 b)) (set.subset_univ a)⟩⟩),
  -- We reach a contradiction, since a ⊃ b and b ⊃ a cannot both be true
  contradiction,
end
