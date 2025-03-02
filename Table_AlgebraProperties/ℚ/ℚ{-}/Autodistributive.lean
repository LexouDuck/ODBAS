import Mathlib.Data.Real.Basic

def sub : ℝ → ℝ → ℝ := λ x y => x - y

-- Define the right left-autodistributive property
def rightLeftAutodistributive (op : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b c : ℝ, op a (op b c) = op (op a b) (op a c)

theorem not_rightLeftAutodistributive_sub : ¬ rightLeftAutodistributive sub := by
  unfold rightLeftAutodistributive

  push_neg
  use 1, 2, 3

  simp [sub]

  norm_num

  exact hnot_eq 
