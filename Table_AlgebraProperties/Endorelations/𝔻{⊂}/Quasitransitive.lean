import data.set.basic

open set

-- Define the strict superset relation
def strict_superset {α : Type*} (a b : set α) : Prop :=
b ⊂ a  -- b is a strict subset of a

-- Theorem for quasitransitivity
theorem quasitransitive_superset {α : Type*} {a b c : set α} :
  strict_superset a b ∧ strict_superset b c ∧ ¬ strict_superset b a ∧ ¬ strict_superset c b →
  strict_superset a c ∧ ¬ strict_superset c a :=
begin
  -- Assume the hypothesis
  rintro ⟨hab, ⟨hbc, hnba, hncb⟩⟩,

  -- We need to prove a ⊃ c (which is a ⊂ c in Lean's set theory)
  split,
  -- Prove a ⊃ c by transitivity
  {
    exact subset.trans hbc hab,  -- Transitivity of ⊂ implies a ⊃ c
  },
  -- Now prove ¬(c ⊃ a)
  {
    intro hca,  -- Assume c ⊃ a
    -- This leads to a contradiction because we already have a ⊃ c (from the first part)
    exact hncb (subset.trans hab hca),
  }
end

example : quasitransitive_superset {1, 2, 3} {1, 2} {1} :=
begin
  -- Set `a = {1, 2, 3}`, `b = {1, 2}`, `c = {1}`
  apply quasitransitive_superset,
  -- Now, provide the witnesses for the proof
  split,
  {
    -- a ⊃ b
    exact set.ssubset_of_subset_ne (set.subset_univ _) (ne_of_subset_of_not_subset (set.subset_univ _) _),
  },
  -- Remaining steps can be similarly structured
end
