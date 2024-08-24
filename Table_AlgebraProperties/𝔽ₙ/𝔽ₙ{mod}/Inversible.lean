import Mathlib.Data.ZMod.Basic

-- n as a prime number
def n : ℕ := 7

-- Define F_n as the finite field with n elements
def F_n := ZMod n

-- Prove that if a is coprime with n, there exists a unique inverse in F_n
example (a : F_n) (h : a ≠ 0) : ∃! a_inv : F_n, a * a_inv = 1 :=
begin
  -- Use the fact that in a finite field, every non-zero element has a unique inverse
  use a⁻¹,
  split,
  { exact (ZMod.mul_inv_cancel h).1, },
  { intros b_inv hb_inv,
    have h_eq := (ZMod.mul_inv_cancel h).1,
    exact ZMod.mul_left_injective h_eq b_inv hb_inv, },
end
