import data.set.basic

universe u

-- Define a set S of subsets of some type (ℝ is Type u)
variables {α : Type u} (S : set (set α))

-- Define a proper superset relation between sets a and b (a ⊃ b means a is a proper superset of b)
def proper_superset (a b : set α) : Prop := a ⊃ b

def antisymmetric {α : Type u} (R : α → α → Prop) : Prop :=
  ∀ ⦃a b : α⦄, R a b → R b a → a = b

-- The proper superset relation is antisymmetric if for all a and b:
-- a ⊃ b and b ⊃ a implies a = b (which should be false for proper supersets).
example : ¬ antisymmetric (@proper_superset α) :=
begin
  -- Assume we have two sets a and b such that a ⊃ b and b ⊃ a
  intro h,
  -- Choose two distinct sets a and b
  let a := {1, 2, 3},
  let b := {1, 2},
  -- By definition, a ⊃ b means a is a proper superset of b, and b ⊃ a is false
  have h1 : proper_superset a b := set.ssubset_def.mpr ⟨set.subset_univ b, set.not_subset.mpr ⟨1, set.mem_singleton 1⟩⟩,
  have h2 : proper_superset b a := _,
  -- But we reach a contradiction, since a ⊃ b and b ⊃ a cannot both be true
  contradiction,
end
