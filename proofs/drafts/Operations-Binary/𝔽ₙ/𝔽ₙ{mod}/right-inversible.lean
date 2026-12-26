import Mathlib.Data.Nat.Gcd
import Mathlib.Data.Nat.Mod

-- Define variables
variables (n a : ℕ)

-- Prove that if gcd(a, n) = 1, then there exists an a⁻¹ such that a * a⁻¹ ≡ 1 (mod n)
example (h : Nat.gcd a n = 1) : ∃ (a_inv : ℕ), a * a_inv % n = 1 :=
begin
  -- Use the fact that gcd(a, n) = 1 implies the existence of an inverse modulo n
  use Nat.modInv a n h,
  -- Verify that the chosen a_inv satisfies the equation
  exact Nat.modInv_spec a n h,
end
