import Mathlib.Data.Rat.Basic

def rat_sub (a b : ℚ) : ℚ := a - b
def anticommutative (a b : ℚ) : Prop :=
  rat_sub a b = - (rat_sub b a)

theorem subtraction_anticommutative : ∀ (a b : ℚ), anticommutative a b := by
  intro a b

  unfold anticommutative rat_sub

  -- Rewrite the right side of the expression, where (- b - a = a - b)
  rw [neg_sub]

  rfl
