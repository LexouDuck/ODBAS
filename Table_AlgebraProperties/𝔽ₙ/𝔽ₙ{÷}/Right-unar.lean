import Mathlib.Data.ZMod.Basic -- Import the module for ℤ/nℤ

open ZMod -- We open the ZMod namespace for convenience

-- Let's assume a nonprime modulus n
variable {n : ℕ} (hn : n ≠ 0)

-- Given a, b, and c in ℤ/nℤ
variable (a b c : ZMod n)

-- The main statement we want to prove is:
theorem division_implies_equality (ha : a ≠ 0) (hb : b.IsUnit) (hc : c.IsUnit) (h : a * b⁻¹ = a * c⁻¹) : b = c :=
begin
  -- If we know a is nonzero and b and c are units (invertible in ℤ/nℤ),
  -- we can multiply both sides of the equation by a⁻¹ to cancel 'a' on both sides.
  have ha_inv : a.IsUnit := (units.mk0 a ha).isUnit, -- 'a' is also invertible as a nonzero element
  have mul_left_cancel : ∀ {x y : ZMod n}, a * x = a * y → x = y :=
    λ x y hxy, (mul_right_inj' ha).mp hxy, -- This follows from the injectivity of multiplication by 'a'
  
  -- Apply this result to our assumption 'h'
  exact mul_left_cancel h,
end
