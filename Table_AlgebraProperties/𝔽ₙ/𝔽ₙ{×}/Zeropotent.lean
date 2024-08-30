import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Basic

variables {F : Type*} [Field F] -- General field `F`

-- Theorem: If a^2 * b = a^2 for all b in a field F, then a must be 0
theorem zero_multiplication_property (a : F) :
  (∀ b : F, (a * a) * b = a * a) ↔ a = 0 :=
begin
  split,
  { -- Forward direction: Assume (∀ b : F, (a * a) * b = a * a)
    intro h,
    -- Take b = 0 to get (a * a) * 0 = a * a
    specialize h 0,
    -- But (a * a) * 0 = 0 in any field
    rw mul_zero at h,
    -- So we have 0 = a * a, implying a = 0 because F is a field (no zero divisors)
    -- Use the fact that `a^2 = 0` in a field implies `a = 0`
    exact mul_self_eq_zero.mp h, 
  },
  { -- Backward direction: Assume a = 0
    intro h,
    -- If a = 0, then (a * a) * b = 0 * b = 0 = a * a for any b
    intro b,
    rw [h, zero_mul, zero_mul],
  },
end

-- Trivial theorem for commutativity of multiplication in fields
theorem multiplication_commutative (a b : F) :
  a * b = b * a :=
begin
  exact mul_comm a b,
end
