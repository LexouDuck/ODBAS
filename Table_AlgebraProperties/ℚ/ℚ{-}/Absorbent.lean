import Mathlib.Data.Rat.Basic

def rat_sub (a b : ℚ) : ℚ := a - b

def absorption_law1 (a b : ℚ) : Prop :=
  rat_sub a (rat_sub a b) = a

def absorption_law2 (a b : ℚ) : Prop :=
  rat_sub a (rat_sub b a) = a

theorem not_absorption_law1 : ¬ ∀ (a b : ℚ), absorption_law1 a b := by
  push_neg
  use 1, 2
  unfold absorption_law1 rat_sub
  norm_num -- (1 - (1 - 2)) = 2 ≠ 1

theorem not_absorption_law2 : ¬ ∀ (a b : ℚ), absorption_law2 a b := by
  push_neg
  use 1, 2
  unfold absorption_law2 rat_sub
  norm_num -- (1 - (2 - 1)) = 0 ≠ 1

-- Alternative counterexample for absorption_law2
example : ¬ ∀ (a b : ℚ), absorption_law2 a b := by
  push_neg
  use 1, 0
  unfold absorption_law2 rat_sub
  norm_num -- (1 - (0 - 1)) = 2 ≠ 1
