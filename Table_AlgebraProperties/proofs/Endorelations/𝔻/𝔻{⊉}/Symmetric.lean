import data.set.basic
def D : Type := { s : set ℕ // s ≠ ∅ } -- Non-empty subsets of natural numbers

def proper_superset (a b : D) : Prop :=
  a.1 ⊃ b.1 -- a is a proper superset of b

example : ∃ (a b : D), proper_superset a b ∧ ¬ proper_superset b a :=
begin
  -- Let us define two sets
  let a : D := ⟨{1, 2}, by simp⟩, -- a = {1, 2}
  let b : D := ⟨{1}, by simp⟩,      -- b = {1}

  -- Show that a is a proper superset of b
  have h1 : proper_superset a b := by
    simp [proper_superset]; exact set.supset_singleton (set.singleton_subset_iff.mpr ⟨by simp⟩),

  -- Show that b is not a proper superset of a
  have h2 : ¬ proper_superset b a := by
    intro h,
    simp [proper_superset] at h,
    -- This gives us a contradiction, as {1} cannot be a proper superset of {1, 2}
    have : {1} ⊇ {1, 2} := h,
    have : {1} = {1, 2} := set.eq_of_subset_of_subset this (set.singleton_subset_iff.mpr ⟨by simp⟩),
    contradiction,

  -- Conclude the example
  exact ⟨a, b, h1, h2⟩,
end
