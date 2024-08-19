import algebra.field
import algebra.group.defs

-- Define a field (use ℝ)
variables {K : Type*} [field K]

-- The following lemma states that in a field, the product of an element and its inverse is 1
lemma mul_inv_eq_one (a : K) (h : a ≠ 0) : a * a⁻¹ = 1 :=
begin
  -- The fact that a is non-zero and hence has an inverse
  exact inv_mul_eq_one a h,
end

-- Similarly, we can show that the inverse of a product is the product of the inverses
lemma inv_mul_eq_one' (a : K) (h : a ≠ 0) : a⁻¹ * a = 1 :=
begin
  -- Applying the same property in reverse
  exact mul_inv_eq_one a h,
end

-- Define a field element 'e' which is the identity for multiplication, i.e., 1
def e : K := 1

-- Check that a * a⁻¹ = e and a⁻¹ * a = e
lemma mul_inv_eq_e (a : K) (h : a ≠ 0) : a * a⁻¹ = e :=
begin
  -- Using the previously defined lemma
  exact mul_inv_eq_one a h,
end

lemma inv_mul_eq_e (a : K) (h : a ≠ 0) : a⁻¹ * a = e :=
begin
  -- Using the previously defined lemma
  exact inv_mul_eq_one' a h,
end
