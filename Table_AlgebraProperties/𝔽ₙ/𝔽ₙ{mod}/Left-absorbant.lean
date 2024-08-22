import data.nat.gcd

-- Define variables
variables (n a : ℕ) (z : ℕ)

-- Check if there exists z such that z * a ≡ z (mod n)
example : ∃ z : ℕ, z * a % n = z :=
begin
  -- If we choose z = 0, then 0 * a % n = 0 which satisfies the condition
  use 0,
  exact (nat.mul_mod_right _ _ _).symm,
end
