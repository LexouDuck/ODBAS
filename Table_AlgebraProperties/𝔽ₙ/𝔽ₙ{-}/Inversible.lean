import algebra.field

-- Define the field and its properties
variable {F : Type*} [field F]

-- Prove that for any element `a`, the product of `a` and its inverse is 1
lemma mul_inv (a : F) : a ≠ 0 → a * a⁻¹ = 1 :=
begin
  -- Use the fact that `a` is a non-zero element in a field
  intro h,
  exact (field.inv_eq_iff_mul_eq_one a).2 (mul_inv_cancel h),
end

-- Prove that the inverse of `a` is unique
lemma unique_inverse (a : F) (a_inv b_inv : F) :
  a * a_inv = 1 → a * b_inv = 1 → a_inv = b_inv :=
begin
  intros ha hb,
  -- Use the property that if `a * a_inv = 1` and `a * b_inv = 1`, then `a_inv = b_inv`
  exact (field.inv_eq_iff_mul_eq_one a).1 (mul_left_inj' ha hb),
end
