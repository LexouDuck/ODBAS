import Mathlib.Data.Set.Basic

variable {D : Type}

-- Define the 'not superset' relation ⊉ between sets in D
def not_superset (a b : Set D) : Prop := ¬ (b ⊆ a)

-- Example showing that the right-unique property does not hold for ⊉
example : ∃ (a b c : Set ℕ), not_superset a b ∧ not_superset a c ∧ b ≠ c := by
  -- Define three sets a, b, and c
  let a := ({1, 2} : Set ℕ)
  let b := ({3} : Set ℕ)
  let c := ({4} : Set ℕ)

  -- Show that a ⊉ b
  have h1 : not_superset a b := by
    intro h
    -- Show that b is not a subset of a
    have b_contains_3 : 3 ∈ b := Set.mem_singleton 3
    rw [Set.subset_def] at h
    specialize h 3 b_contains_3
    -- Contradiction: 3 is not in a
    cases h

  -- Show that a ⊉ c
  have h2 : not_superset a c := by
    intro h
    -- Show that c is not a subset of a
    have c_contains_4 : 4 ∈ c := Set.mem_singleton 4
    rw [Set.subset_def] at h
    specialize h 4 c_contains_4
    -- Contradiction: 4 is not in a
    cases h

  -- Show that b ≠ c
  have b_ne_c : b ≠ c := by
    intro h
    -- b = {3}, c = {4}, and {3} ≠ {4}
    have b_contains_3 : 3 ∈ b := Set.mem_singleton 3
    have c_contains_4 : 4 ∈ c := Set.mem_singleton 4
    rw [h] at b_contains_3
    -- Contradiction: 3 is not equal to 4
    have : 3 = 4 := Set.mem_singleton_iff.mp b_contains_3
    cases this

  -- Conclude with an example
  exact ⟨a, b, c, h1, h2, b_ne_c⟩
