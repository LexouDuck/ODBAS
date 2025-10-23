import Mathlib.Algebra.Group.Defs

variable {G : Type*} [Group G] (a : G)

lemma exists_inverse : ∃ (a_inv : G), a * a_inv = 1 :=
  ⟨a⁻¹, mul_right_inv a⟩

@[simp] lemma inverse_property : a * a⁻¹ = 1 :=
  mul_right_inv a
