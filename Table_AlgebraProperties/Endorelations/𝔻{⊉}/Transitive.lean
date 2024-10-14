import data.set.basic
def D : Type := { s : set ℕ // s ≠ ∅ } -- Non-empty subsets of natural numbers

def proper_superset (a b : D) : Prop :=
  a.1 ⊃ b.1 -- a is a proper superset of b

example : ∃ (a b c : D), proper_superset a b ∧ proper_superset b c ∧ ¬ proper_superset a c :=
begin
  -- Let us define three sets
  let a : D := ⟨{1, 2, 3}, by simp⟩, -- a = {1, 2, 3}
  let b : D := ⟨{1, 2}, by simp⟩,     -- b = {1, 2}
  let c : D := ⟨{2}, by simp⟩,        -- c = {2}

  have h1 : proper_superset a b := by
    simp [proper_superset]; exact set.supset_singleton (set.singleton_subset_iff.mpr ⟨by simp⟩),

  have h2 : proper_superset b c := by
    simp [proper_superset]; exact set.supset_singleton (set.singleton_subset_iff.mpr ⟨by simp⟩),


  have h3 : ¬ proper_superset a c := by
    intro h,
    simp [proper_superset] at h,
    -- This gives us a contradiction, as {1, 2, 3} is not a proper superset of {2}
    have : {1, 2, 3} ⊇ {2} := h,
    have : {1, 2, 3} = {2} := set.eq_of_subset_of_subset this (set.singleton_subset_iff.mpr ⟨by simp⟩),
    contradiction,

  -- Conclude the example
  exact ⟨a, b, c, h1, h2, h3⟩,
end
