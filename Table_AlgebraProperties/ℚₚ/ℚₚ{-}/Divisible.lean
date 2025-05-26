import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b : ℚp p)

 -- Definition of Right Divisibility for Subtraction
 def IsRightDivisible (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ a b : ℚp p, ∃ x : ℚp p, op a x = b

 -- Definition of Left Divisibility for Subtraction
 def IsLeftDivisible (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ a b : ℚp p, ∃ y : ℚp p, op y a = b

 -- Claim: Subtraction has the Right Divisibility Property

 theorem subtraction_has_right_divisibility : IsRightDivisible (fun x y => x - y) := by
  unfold IsRightDivisible
  intro a b
  -- We need to find an x such that a - x = b
  -- Let x = a - b. Then a - (a - b) = a - a + b = 0 + b = b

  use a - b  -- Choose x = a - b
  simp  -- Simplifies a - (a - b) to b
 -- Claim: Subtraction has the Left Divisibility Property

 theorem subtraction_has_left_divisibility : IsLeftDivisible (fun x y => x - y) := by
  unfold IsLeftDivisible
  intro a b
  -- We need to find a y such that y - a = b
  -- Let y = a + b. Then (a + b) - a = a - a + b = 0 + b = b

  use a + b  -- Choose y = a + b

  -- Prove that (a + b) - a = b
  have : (a + b) - a = b := by ring_nf
  exact this
