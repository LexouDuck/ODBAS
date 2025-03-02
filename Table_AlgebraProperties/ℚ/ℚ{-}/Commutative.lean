import Mathlib.Data.Rat.Basic

def rat_sub (a b : ℚ) : ℚ := a - b

def commutative (a b : ℚ) : Prop :=
  rat_sub a b = rat_sub b a

theorem subtraction_not_commutative : ¬ ∀ (a b : ℚ), commutative a b := by
  -- show there exist a and b such that rat_sub a b ≠ rat_sub b a
  push_neg

  -- Choose a = 2 and b = 1 as our counterexample.
  use 2, 1

  unfold commutative rat_sub


  simp
  norm_cast
  
  exact one_ne_neg_one
