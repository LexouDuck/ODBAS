import Mathlib.Data.Rat.Basic


def S : Type := Rat
def op (a b : S) : S := a * b
def left_divisible (a b : S) : Prop :=
  ∃ x : S, a = op x b

-- Check if the left-divisible property holds: ∀ a b ∈ S, ∃ x ∈ S, a = x ○ b
theorem left_divisible_property_fails : ¬ ∀ a b : S, left_divisible a b := by
  push_neg -- Change from negation of forall to existence of a counterexample

  -- Choose a = 1 and b = 0. This will be our counterexample.
  use 1, 0
  intro h -- Assume that there exists some x such that 1 = x * 0
  cases' h with x hx
  unfold op at hx
  simp at hx

  -- Now hx says 1 = 0. 
  exact one_ne_zero hx
