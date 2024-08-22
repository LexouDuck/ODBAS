import data.nat.gcd -- Import the gcd module

-- Define n as a natural number
variables (n : ℕ) (a : ℕ)

-- The field F_n is implicitly defined as integers modulo n
-- Prove that if gcd(a, n) = 1, then there exists an a⁻¹ such that a * a⁻¹ ≡ 1 (mod n)
example (h : nat.gcd a n = 1) : ∃ (a_inv : ℕ), a * a_inv ≡ 1 [MOD n] :=
begin
  -- Use the fact that gcd(a, n) = 1 implies the existence of an inverse modulo n
  use nat.mod_inv a n h,
  -- Verify that the chosen a_inv satisfies the equation
  exact nat.mod_inv_spec a n h,
end
