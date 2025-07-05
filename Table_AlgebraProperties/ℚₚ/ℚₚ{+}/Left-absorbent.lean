import Mathlib.NumberTheory.Padics.PadicNumbers

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- An element `e` is an additive identity in ℚₚ if `a + e = a` and `e + a = a` for all `a`. -/
def IsAdditiveIdentity (e : ℚ_[p]) : Prop :=
  ∀ a : ℚ_[p], a + e = a ∧ e + a = a

theorem zero_is_additive_identity : IsAdditiveIdentity (0 : ℚ_[p]) := by
  intro a
  constructor
  · exact add_zero a
  · exact zero_add a

example (a : ℚ_[p]) : a + 0 = a := add_zero a
example (a : ℚ_[p]) : 0 + a = a := zero_add a
