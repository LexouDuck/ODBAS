import data.zmod.basic

-- Define the field F_p (where p is prime)
variables {p : ℕ} [fact p.prime]

-- Assume a, b, c are elements of F_p
variables (a b c : zmod p)

-- Theorem: If a * b = a * c and a ≠ 0, then b = c
theorem eq_of_mul_eq_mul_left (h : a ≠ 0) : a * b = a * c → b = c :=
begin
  intro h_mul,
  -- Multiply both sides by a⁻¹ (inverse of a)
  have h_inv : a⁻¹ * (a * b) = a⁻¹ * (a * c), from congr_arg (λ x, a⁻¹ * x) h_mul,
  -- Simplify using the associative property and inverse property
  simp [mul_assoc, mul_inv_cancel h] at h_inv,
  exact h_inv,
end
