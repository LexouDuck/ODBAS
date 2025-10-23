import Mathlib.NumberTheory.Padics.PadicNumbers

variable (p : ℕ) [Fact (Nat.Prime p)]

-- Definition of Left Cancellation Property for Subtraction
def HasLeftCancellation (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ a b c : ℚ_[p], op a b = op a c → b = c

-- Definition of Right Cancellation Property for Subtraction
def HasRightCancellation (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ a b c : ℚ_[p], op b a = op c a → b = c

-- Subtraction has Left Cancellation
theorem subtraction_has_left_cancellation : HasLeftCancellation p (fun x y : ℚ_[p] => x - y) := by
  unfold HasLeftCancellation
  intro a b c h
  -- Convert subtraction to addition of negative
  simp only [sub_eq_add_neg] at h
  -- The equation is now a + -b = a + -c
  -- Cancel a from both sides using add_left_cancel
  apply neg_inj.mp (add_left_cancel h)

-- Subtraction has Right Cancellation  
theorem subtraction_has_right_cancellation : HasRightCancellation p (fun x y : ℚ_[p] => x - y) := by
  unfold HasRightCancellation
  intro a b c h
  -- Convert subtraction to addition of negative
  simp only [sub_eq_add_neg] at h
  -- The equation is now b + -a = c + -a
  -- Cancel -a from both sides using add_right_cancel
  exact add_right_cancel h
