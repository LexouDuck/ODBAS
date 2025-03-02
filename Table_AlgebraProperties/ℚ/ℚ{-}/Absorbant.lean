import Mathlib.Data.Rat.Basic

def rat_sub (a b : ℚ) : ℚ := a - b
def absorption_law1 (a b : ℚ) : Prop :=
  rat_sub a (rat_sub a b) = a

def absorption_law2 (a b : ℚ) : Prop :=
  rat_sub a (rat_sub b a) = a

theorem not_absorption_law1 : ¬ ∀ (a b : ℚ), absorption_law1 a b := by
  -- To disprove a universal statement, show there exists a case where it fails.
  push_neg

  -- Provide the counterexample a = 1, b = 2.
  use 1, 2

  unfold absorption_law1 rat_sub


  simp

  exact Nat.succ_ne_self 1

theorem not_absorption_law2 : ¬ ∀ (a b : ℚ), absorption_law2 a b := by
  
  push_neg
  use 1, 2

  -- Unfold the definitions of the operations.
  unfold absorption_law2 rat_sub

  -- Simplify the expression using arithmetic. This results in `0 ≠ 1`.
  simp

  exact Nat.zero_ne_one
example : ¬ ∀ (a b : ℚ), absorption_law2 a b := by
  push_neg
  use 1, 0 -- Example with a ≠ b
  unfold absorption_law2 rat_sub
  simp -- Simplifies to 0 ≠ 1
  exact Nat.zero_ne_one
