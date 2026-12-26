import data.set.basic

def D : Type := { s : set ℕ // s ≠ ∅ } -- Non-empty subsets of natural numbers

def proper_superset (a b : D) : Prop :=
  a.1 ⊃ b.1 -- a is a proper superset of b

-- Example of showing the relation is not anti-transitive
example : ∃ (a b c : D), proper_superset a b ∧ proper_superset b c ∧ ¬ proper_superset a c :=
begin
  -- Let us define three sets
  let a : D := ⟨{1, 2}, by simp⟩, -- a = {1, 2}
  let b : D := ⟨{1}, by simp⟩,      -- b = {1}
  let c : D := ⟨∅, by simp⟩,         -- c = {}

  -- Show that a is a proper superset of b
  have h1 : proper_superset a b := by
    simp [proper_superset]; exact set.supset_singleton (set.singleton_subset_iff.mpr ⟨by simp⟩),

  -- Show that b is a proper superset of c
  have h2 : proper_superset b c := by
    simp [proper_superset]; exact set.empty_subset (set.singleton_subset_iff.mpr ⟨by simp⟩),

  -- Show that a is also a proper superset of c
  have h3 : proper_superset a c := by
    simp [proper_superset]; exact set.supset_empty (set.empty_subset (set.singleton_subset_iff.mpr ⟨by simp⟩)),

  -- Conclude that there exist a, b, c such that proper_superset a b, proper_superset b c, and ¬ proper_superset a c
  exact ⟨a, b, c, h1, h2, h3⟩,
end
