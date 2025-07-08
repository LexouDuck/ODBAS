import Mathlib.NumberTheory.Padics.PadicNumbers

variable (p : ℕ) [Fact (Nat.Prime p)] (a : ℚ_[p])

-- Definition with explicit p parameter
def IsSubtractiveIdentity (p : ℕ) [Fact (Nat.Prime p)] (e : ℚ_[p]) : Prop :=
  ∀ a : ℚ_[p], a - e = a

-- Theorem with explicit p parameter
theorem zero_is_subtractive_identity : IsSubtractiveIdentity p (0 : ℚ_[p]) := by
  unfold IsSubtractiveIdentity
  intro a
  simp

-- Alternative proof
theorem zero_is_subtractive_identity' : IsSubtractiveIdentity p (0 : ℚ_[p]) := by
  unfold IsSubtractiveIdentity
  intro a
  exact sub_zero a

-- Example
example : a - 0 = a := sub_zero a
