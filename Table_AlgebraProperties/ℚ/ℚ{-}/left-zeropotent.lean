import Mathlib.Data.Rat.Basic

def op (a b : ℚ) : ℚ := a - b

-- The left-zero potent property states that a ○ (b ○ c) = a for all a, b, c ∈ S.
def left_zero_potent (op : ℚ → ℚ → ℚ) : Prop :=
  ∀ a b c : ℚ, op a (op b c) = a

example : ¬ left_zero_potent op := by
  unfold left_zero_potent
  push_neg
  use 1, 2, 3
  have : op 1 (op 2 3) = 2 := by
    unfold op
    norm_num

  exact (by norm_num : 2 ≠ 1)
