import Mathlib.Data.ZMod.Basic

-- Define the field F_p (where p is prime)
variables {p : ℕ} [Fact (Nat.Prime p)]

-- Assume a, b, c are elements of F_p
variables (a b c : ZMod p)

-- Theorem: If a * b = a * c and a ≠ 0, then b = c
theorem eq_of_mul_eq_mul_left (h : a ≠ 0) (h_mul : a * b = a * c) : b = c :=
begin
  -- Multiply both sides by a⁻¹ (inverse of a)
  have h_inv : a⁻¹ * (a * b) = a⁻¹ * (a * c),
  { exact congr_arg (λ x, a⁻¹ * x) h_mul },
  
  -- Simplify using the associative property and inverse property
  simp only [mul_assoc, mul_inv_cancel h] at h_inv,
  exact h_inv,
end
