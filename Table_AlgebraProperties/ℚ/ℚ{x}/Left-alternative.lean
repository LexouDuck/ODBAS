import Mathlib.Data.Rat.Basic

theorem rat_mul_left_alternative (a b : ℚ) : a * (a * b) = (a * a) * b := by
  -- Multiplication of rational numbers is associative
  rw [mul_assoc]

-- Example usage
def test_rat_mul_left_alternative : Bool :=
  let a := (3 : ℚ)
  let b := (5 / 2 : ℚ)
  a * (a * b) = (a * a) * b
