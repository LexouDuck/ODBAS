import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic

-- Define p as a prime number
def p : ℕ := 5

-- Define F_p as the finite field with p elements
def F_p := ZMod p

-- Example: Prove if a * b = b⁻¹ * a
example (a b : F_p) (h : b ≠ 0) : a * b = b⁻¹ * a :=
begin
  -- Use the fact that in a finite field, multiplying by the inverse gives the identity element
  -- and simplify the proof
  rw [ZMod.mul_inv_cancel h, mul_comm],
end
