import Mathlib.Data.Set.Basic

-- Let S be any type (we think of S as our set)
variable {S : Type*}

-- The power set of S, denoted as `Set S` in Lean 4, represents all subsets of S.
-- Let's define elements a, b, c, d to be subsets of S
variables (a b c d : Set S)

-- Define the subset relation in Lean
example : Prop := a ⊆ b

-- Define the negation of the subset relation
example : Prop := ¬ (a ⊆ b)

-- Now we want to express the general statement:
-- For every pair of subsets `a` and `b` in the power set `Set S`,
-- the negation of `a ⊆ b` holds under certain conditions.

example (a b : Set S) : Prop := ¬ (a ⊆ b)

-- To show this for all subsets, we can use the `∀` quantifier in Lean

theorem neg_subset_relation : ∀ (a b : Set S), ¬ (a ⊆ b) ↔ ∃ (x ∈ a), x ∉ b := by
  intros a b
  constructor
  · -- Forward implication
    intro h
    by_contra h'
    -- Suppose there does not exist an `x ∈ a` such that `x ∉ b`
    push_neg at h'
    -- Then `a ⊆ b`
    have subset_ab : a ⊆ b := h'
    -- This contradicts our assumption `¬(a ⊆ b)`
    contradiction
  · -- Backward implication
    intro h
    intro subset_ab
    -- From `a ⊆ b`, we have that all `x ∈ a` implies `x ∈ b`
    rcases h with ⟨x, ha, hb⟩
    apply hb
    apply subset_ab ha

end
