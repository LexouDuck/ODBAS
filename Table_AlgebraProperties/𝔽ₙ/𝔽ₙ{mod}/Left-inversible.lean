import data.zmod.basic -- Import module for finite fields

-- Define n as a natural number
variables (n : ℕ) (a : ℕ)

-- Define F_n as integers modulo n
def F_n := zmod n

-- Prove the existence of a multiplicative inverse
example (a : ℕ) (h : gcd a n = 1) : ∃ a_inv : ℕ, a_inv * a ≡ 1 [MOD n] :=
begin
  -- Use the fact that the gcd condition ensures the existence of an inverse
  use (a⁻¹ : F_n),
  exact (nat.coprime_gcd_eq_one a n h).symm,
end
