import Mathlib.NumberTheory.Padics.PadicNumbers

variable (p : ℕ) [Fact (Nat.Prime p)]

-- Definition of Right Divisibility for Subtraction
def IsRightDivisible (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ a b : ℚ_[p], ∃ x : ℚ_[p], op a x = b

-- Definition of Left Divisibility for Subtraction
def IsLeftDivisible (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ a b : ℚ_[p], ∃ y : ℚ_[p], op y a = b

-- Subtraction has the Right Divisibility Property
theorem subtraction_has_right_divisibility : IsRightDivisible p (fun x y : ℚ_[p] => x - y) := by
  unfold IsRightDivisible
  intro a b
  -- Solution: x = a - b
  use a - b
  -- Prove a - (a - b) = b
  ring

-- Subtraction has the Left Divisibility Property
theorem subtraction_has_left_divisibility : IsLeftDivisible p (fun x y : ℚ_[p] => x - y) := by
  unfold IsLeftDivisible
  intro a b
  -- Solution: y = a + b
  use a + b
  -- Prove (a + b) - a = b
  ring
