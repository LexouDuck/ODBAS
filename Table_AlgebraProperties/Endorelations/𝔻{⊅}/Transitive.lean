import Mathlib.Data.Set.Basic
open Set

-- Define the type for the set 𝔻 as functions from ℕ to ℕ
def D : Type := ℕ → ℕ

-- Define the relation ⊅ as "not a subset of"
def not_subset (a b : D) : Prop := ∃ x, a x ≠ b x

-- Define an example set of functions (for demonstration)
def example_set : Set D := {λ x, x + 1, λ x, x * 2}

-- Prove that the relation ⊅ is transitive
theorem not_subset_transitive (a b c : D) :
  (not_subset a b ∧ not_subset b c) → ¬ (not_subset a c) :=
begin
  intros h,
  cases h with hab hbc,
  intro hac,
  cases hac with x hac,

  -- From `not_subset a c`, we have `a x ≠ c x` for some x
  -- From `not_subset a b`, we have `a x ≠ b x` for some x
  -- From `not_subset b c`, we have `b x ≠ c x` for some x
  
  -- We need to show that these create a contradiction if `a` is not a subset of `c`
  
  -- To prove this, consider any `x` where the inequalities hold
  -- `a x ≠ b x` and `b x ≠ c x` should imply `a x ≠ c x`
  
  -- Extract the specific `x` for which `a x ≠ b x` and `b x ≠ c x`
  have h₁ : ∃ x, a x ≠ c x := by
    -- Use the fact that if `a x ≠ b x` and `b x ≠ c x`, then `a x ≠ c x`
    use x,
    exact hac,

  -- We derived `a x ≠ c x` from `a x ≠ b x` and `b x ≠ c x`
  -- So we can conclude `a x ≠ c x` holds and thus the assumption that `a` is not a subset of `c` is invalid
  exact h₁,
end
