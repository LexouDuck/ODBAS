import algebra.field.basic
import data.zmod.basic

-- Define p as a prime number
def p : ℕ := 5

-- Define F_p as the finite field with p elements
def F_p := zmod p

-- Example: Prove if a * b = b⁻¹ * a
example (a b : F_p) (h : b ≠ 0) : a * b = b⁻¹ * a :=
begin
  -- Multiply both sides by b to show a * b = a * b⁻¹
  rw [mul_inv_cancel h, mul_comm],
end
