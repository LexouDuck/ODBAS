import data.set.basic

def D : Type := { s : set ℕ // s ≠ ∅ } -- Non-empty subsets of natural numbers
def proper_superset (a b : D) : Prop :=
  a.1 ⊃ b.1 -- a is a proper superset of b

example : ∃ (a b c : D), proper_superset a c ∧ ¬ (proper_superset a b ∨ proper_superset b c) :=
begin
  -- Let us define three sets
  let a : D := ⟨{1, 2}, by simp⟩, -- a = {1, 2}
  let b : D := ⟨{1}, by simp⟩,     -- b = {1}
  let c : D := ⟨{1}, by simp⟩,     -- c = {1}

  -- Show that a is a proper superset of c
  have h1 : proper_superset a c := by
    simp [proper_superset]; exact set.supset_singleton (set.singleton_subset_iff.mpr ⟨by simp⟩),

  -- Show that it is not true that a is a proper superset of b or b is a proper superset of c
  have h2 : ¬ (proper_superset a b ∨ proper_superset b c) := by
    intro h,
    cases h with h_ab h_bc,
    -- Show that a is not a proper superset of b
    simp [proper_superset] at h_ab,
    have : a.1 ⊇ b.1 := h_ab,
    have : a.1 = b.1 := set.eq_of_subset_of_subset this (set.singleton_subset_iff.mpr ⟨by simp⟩),
    contradiction,

    -- Show that b is not a proper superset of c
    simp [proper_superset] at h_bc,
    have : b.1 ⊇ c.1 := h_bc,
    have : b.1 = c.1 := set.eq_of_subset_of_subset this (set.singleton_subset_iff.mpr ⟨by simp⟩),
    contradiction,

  -- Conclude the example
  exact ⟨a, b, c, h1, h2⟩,
end

-- Example to show the theorem works
example : ∃ (a b c : D), 
  proper_superset a b ∧ proper_superset b c ∧ ¬ proper_superset b a ∧ ¬ proper_superset c b :=
begin
  let a : D := ⟨{1, 2}, by simp⟩, -- a = {1, 2}
  let b : D := ⟨{1}, by simp⟩,      -- b = {1}
  let c : D := ⟨∅, by simp⟩,          -- c = {}

  -- Show that a is a proper superset of b
  have hab : proper_superset a b := by
    simp [proper_superset]; exact set.supset_singleton (set.singleton_subset_iff.mpr ⟨by simp⟩),
  
  -- Show that b is a proper superset of c
  have hbc : proper_superset b c := by
    simp [proper_superset]; exact set.supset_empty (by simp),

  -- Show that b is not a proper superset of a
  have hba : ¬ proper_superset b a := by
    intro h,
    simp [proper_superset] at h,
    -- This gives us a contradiction, as {1} cannot be a proper superset of {1, 2}
    have : {1} ⊇ {1, 2} := h,
    have : {1} = {1, 2} := set.eq_of_subset_of_subset this (set.singleton_subset_iff.mpr ⟨by simp⟩),
    contradiction,

  -- Show that c is not a proper superset of b
  have hcb : ¬ proper_superset c b := by
    intro h,
    simp [proper_superset] at h,
    -- This gives us a contradiction, as ∅ cannot be a proper superset of {1}
    have : ∅ ⊇ {1} := h,
    contradiction,

  -- Conclude the example
  exact ⟨a, b, c, hab, hbc, hba, hcb⟩,
end

