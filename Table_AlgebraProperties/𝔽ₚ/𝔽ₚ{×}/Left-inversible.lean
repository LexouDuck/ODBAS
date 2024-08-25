import Mathlib.Algebra.Field
import Mathlib.Data.Fintype.Basic

-- Define the field F_p
variables (F : Type*) [Field F] (a : F)

-- Assumption: a is a non-zero element of the field
variables (h : a ≠ 0)

-- Define the multiplicative inverse of a
-- This is built into Lean for fields, but we'll refer to it explicitly.
noncomputable def a_inv : F := a⁻¹

-- Prove that a_inv * a = 1
lemma inverse_property : a_inv * a = 1 :=
begin
  -- Use the fact that `a_inv` is defined as the multiplicative inverse of `a`
  -- By definition, a_inv * a = 1 when a ≠ 0
  exact inv_mul_eq_one a h,
end
