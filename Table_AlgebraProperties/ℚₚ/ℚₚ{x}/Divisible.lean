import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b : ℚp p)

 -- Definition of Right Divisibility for Multiplication, assuming a ≠ 0
 def IsRightDivisibleMul (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ a b : ℚp p, a ≠ 0 → ∃ x : ℚp p, op a x = b

 -- Definition of Left Divisibility for Multiplication, assuming a ≠ 0
 def IsLeftDivisibleMul (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ a b : ℚp p, a ≠ 0 → ∃ y : ℚp p, op y a = b

 theorem multiplication_has_right_divisibility : IsRightDivisibleMul (fun x y => x * y) := by
  unfold IsRightDivisibleMul
  intro a b h  -- Assume a ≠ 0

  -- We need to find an x such that a * x = b
  -- Let x = b / a.  Then a * (b / a) = b (since a ≠ 0)

  use b / a  -- Choose x = b / a

  -- Prove that a * (b / a) = b
  have : a * (b / a) = b := mul_div_cancel' b h
  exact this

 -- Claim: Multiplication has the Left Divisibility Property (assuming a ≠ 0)
 theorem multiplication_has_left_divisibility : IsLeftDivisibleMul (fun x y => x * y) := by
  unfold IsLeftDivisibleMul
  intro a b h  -- Assume a ≠ 0

  -- We need to find a y such that y * a = b
  -- Let y = b / a. Then (b / a) * a = b (since a ≠ 0)

  use b / a  -- Choose y = b / a

  -- Prove that (b / a) * a = b
  have : (b / a) * a = b := div_mul_cancel' b h
  exact this
