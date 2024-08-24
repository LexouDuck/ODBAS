import Mathlib.GroupTheory.GroupDef
import Mathlib.Algebra.Group.Defs

-- Assume a group `G`
variables {G : Type*} [Group G]

-- Prove that for any element `a` in `G`, there exists an inverse `a_inv` such that
-- `a * a_inv = 1` and `a_inv * a = 1`
lemma exists_inverse (a : G) : ∃ (a_inv : G), a * a_inv = 1 ∧ a_inv * a = 1 :=
begin
  -- By definition of a group, every element `a` has an inverse `a⁻¹`
  -- We use `a⁻¹`, which is the inverse of `a` in a group
  use a⁻¹,
  split,
  -- Prove that `a * a⁻¹ = 1` (where `1` is the identity element)
  exact Group.inv_mul_self a,
  -- Prove that `a⁻¹ * a = 1`
  exact Group.mul_inv_self a,
end
