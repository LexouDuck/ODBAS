import Mathlib.Data.Rat.Basic


def S : Type := Rat
def op (a b : S) : S := a * b
def right_divisible (a b : S) : Prop :=
  ∃ x : S, a = op b x

-- Check if the right-divisible property holds: ∀ a b ∈ S, ∃ x ∈ S, a = b ○ x
theorem right_divisible_property_fails : ¬ ∀ a b : S, right_divisible a b := by
  push_neg -- Change from negation of forall to existence of a counterexample

  use 1, 0
  intro h -- Assume that there exists some x such that 1 = 0 * x
  cases' h with x hx 
  unfold op at hx
  simp at hx

  -- Now hx says 1 = 0.
  exact one_ne_zero hx
