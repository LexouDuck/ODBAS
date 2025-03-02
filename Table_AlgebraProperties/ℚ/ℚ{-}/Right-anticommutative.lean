import Mathlib.Data.Rat.Basic

def rat_sub (a b : ℚ) : ℚ := a - b

def right_anticommutative (a b : ℚ) : Prop :=
  rat_sub a b = - (rat_sub b a)

theorem subtraction_right_anticommutative : ∀ (a b : ℚ), right_anticommutative a b := by
  -- Introduce arbitrary rational numbers a and b.
  intro a b
  unfold right_anticommutative rat_sub

  -- The rewrite `neg_sub` is from the Mathlib library and it expresses: `-(b - a) = a - b`.
  rw [neg_sub]

  rfl
