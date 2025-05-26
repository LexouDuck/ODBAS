 import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b c : ℚp p)

 -- Definition of Left Cancellation Property for Subtraction
 def HasLeftCancellation (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ a b c : ℚp p, op a b = op a c → b = c

 -- Definition of Right Cancellation Property for Subtraction
 def HasRightCancellation (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ a b c : ℚp p, op b a = op c a → b = c

 -- Claim: Subtraction has the Left Cancellation Property

 theorem subtraction_has_left_cancellation : HasLeftCancellation (fun x y => x - y) := by
  unfold HasLeftCancellation
  intro a b c h -- Assume a - b = a - c
  -- Goal: show b = c

  -- rewrite the equation a - b = a - c as a + -b = a + -c
  -- then simplify. Since there is a to the left on both sides, that cancels out
  -- yielding -b = -c, and we multiply by -1 to arrive at b = c
  rw [sub_eq_add_neg] at h
  rw [sub_eq_add_neg] at h
  rw [add_right_cancel h]

  --If -b = -c then b = c
  have h1 : -b = -c := h
  simp at h1
  exact h1

 -- Claim: Subtraction has the Right Cancellation Property

 theorem subtraction_has_right_cancellation : HasRightCancellation (fun x y => x - y) := by
  unfold HasRightCancellation
  intro a b c h -- Assume b - a = c - a
  -- Goal: show b = c

  --Rewrite b - a = c - a as b + -a = c + -a
  rw [sub_eq_add_neg] at h
  rw [sub_eq_add_neg] at h
  rw [add_right_cancel h]
  exact h
