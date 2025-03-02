import Mathlib.Data.Rat.Basic


def rat_sub (a b : ℚ) : ℚ := a - b
def left_anticommutative (a b : ℚ) : Prop :=
  rat_sub b a = - (rat_sub a b)

theorem subtraction_left_anticommutative : ∀ (a b : ℚ), left_anticommutative a b := by
  -- Introduce arbitrary rational numbers a and b.
  intro a b

  unfold left_anticommutative rat_sub

  -- The rewrite `sub_neg` states (b-a) = -(a-b), which we need for this theorem to hold.
  rw [sub_neg]

  rfl
