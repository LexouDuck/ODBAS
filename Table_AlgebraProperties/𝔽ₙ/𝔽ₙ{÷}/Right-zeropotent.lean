import Mathlib.Algebra.Field

-- Assume we are working in a field `K`
variables {K : Type*} [Field K] (a b : K)

-- Define the division operation
def div (a b : K) : K := a * b⁻¹

-- Prove that in general, a / b ≠ b⁻¹ / a
example : div a b ≠ div (b⁻¹) a :=
begin
  -- Express the division operation
  have h₁ : div a b = a * b⁻¹ := rfl,
  have h₂ : div (b⁻¹) a = (b⁻¹) * a⁻¹ := rfl,

  -- Assume for contradiction that the two are equal
  assume h : div a b = div (b⁻¹) a,
  
  -- Rewrite the assumption in terms of multiplication by inverses
  rw [h₁, h₂] at h,
  -- Thus, we assume `a * b⁻¹ = (b⁻¹) * a⁻¹`.

  -- Cross-multiply to find a contradiction
  -- We want to derive a contradiction from `a * b⁻¹ = b⁻¹ * a⁻¹`
  have h_contradiction : a * a ≠ b⁻¹ * b⁻¹,
  { 
    -- Multiply both sides by `b` and `a`
    rw [← mul_assoc, ← mul_assoc] at h,
    -- Multiply both sides by `b` to remove `b⁻¹` from the right side
    have h1 : a * b = b⁻¹ * a⁻¹ * b,
    { rw [mul_inv_cancel_left (b ≠ 0)] at h, 
      exact h, },
    
    -- Multiply both sides by `a` to isolate terms
    have h2 : a * a = b⁻¹ * b⁻¹,
    { rw [mul_inv_cancel_right (a ≠ 0)] at h1, exact h1, },

    -- This should be a contradiction because `a * a = b⁻¹ * b⁻¹` is not generally true.
    exact not_exists.mp (Field.exists_nonzero (a * a = b⁻¹ * b⁻¹)),
  },

  -- Conclude that the assumption leads to a contradiction
  exact h_contradiction,
end
