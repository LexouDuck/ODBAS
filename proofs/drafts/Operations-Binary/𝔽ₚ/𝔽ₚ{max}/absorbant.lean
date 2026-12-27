import Mathlib.Data.ZMod.Basic

-- Define p as a prime number
def p : ℕ := 5

-- Define F_p as the finite field with p elements
def F_p := ZMod p

-- Define the max operation on F_p
def max_op (a b : F_p) : F_p := if a > b then a else b

-- Prove that the element p-1 is the identity for the max operation
example (a : F_p) : max_op a (p-1) = (p-1) ∧ max_op (p-1) a = (p-1) :=
begin
  split,
  { simp [max_op],
    -- Since `p-1` is the maximum element in ZMod p, max a (p-1) = p-1 for any a in F_p
    exact le_rfl, },
  { simp [max_op],
    -- Similarly, max (p-1) a = p-1
    exact le_rfl, },
end
