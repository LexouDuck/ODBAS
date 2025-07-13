import Mathlib.Algebra.Group.Defs

variable {G : Type*} [Group G]

/-- In any group, every element satisfies the inverse properties -/
@[simp] theorem inverse_property (a : G) : a * a⁻¹ = 1 ∧ a⁻¹ * a = 1 := by
  exact ⟨mul_right_inv a, mul_left_inv a⟩

/-- Alternative version as separate lemmas -/
@[simp] lemma mul_inv_self (a : G) : a * a⁻¹ = 1 := mul_right_inv a
@[simp] lemma inv_mul_self (a : G) : a⁻¹ * a = 1 := mul_left_inv a

/-- More explicit version showing the inverse properties -/
example (a : G) : ∃ (inv_a : G), a * inv_a = 1 ∧ inv_a * a = 1 := by
  use a⁻¹
  exact inverse_property a
