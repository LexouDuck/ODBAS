import data.fintype.basic
import field_theory.finite.basic
import data.real.basic

open_locale classical

-- Define the fact that in a finite field, every non-zero element has a multiplicative inverse
theorem field_inverse_exists {p : ℕ} [hp : fact (nat.prime p)] :
  ∀ (a : ℤ) (h : a ≠ 0), ∃ b : ℤ, a * b = 1 :=
begin
  -- We need to use the fact that ℤ/pℤ is a field if p is prime
  let k := ℤ / p,
  let F := field_of_finite k,

  -- By properties of finite fields, every non-zero element has an inverse
  exact field.exists_inv h,
end

-- Define and prove that in a finite field ℤ/pℤ, the inverse of an element exists and satisfies the identity
theorem field_inverse_correct {p : ℕ} [hp : fact (nat.prime p)] (a : ℤ) (h : a ≠ 0) :
  ∃ (a_inv : ℤ), a * a_inv = 1 :=
begin
  -- Use the previously defined theorem to find the inverse
  exact field_inverse_exists a h,
end
