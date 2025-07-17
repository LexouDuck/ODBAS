import Mathlib.Algebra.Group.Defs

variable {G : Type*} [Group G] (a : G)

-- Every element in a group has an inverse (using the correct Mathlib4 name)
lemma exists_inverse : ∃ (a_inv : G), a * a_inv = 1 :=
  ⟨a⁻¹, mul_inv_self a⟩

-- The inverse property (using the correct Mathlib4 name)
@[simp] lemma inverse_property : a * a⁻¹ = 1 :=
  mul_inv_self a
