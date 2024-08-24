import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.GCD.Basic

-- Define n as a natural number
variables (n : ℕ) (a : ℕ)

-- Define F_n as integers modulo n
def F_n := ZMod n

-- Prove the existence of a multiplicative inverse
example (a : ℕ) (h : Nat.gcd a n = 1) : ∃ a_inv : F_n, a_inv * a = 1 :=
begin
  -- Use the fact that the gcd condition ensures the existence of an inverse
  let a_inv := (a : F_n)⁻¹,
  use a_inv,
  -- Prove that a_inv * a = 1
  exact (ZMod.mul_inv_eq_one (a : F_n) a_inv).symm,
end
