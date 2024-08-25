import Mathlib.Data.ZMod.Basic -- Import finite field module

-- Define p as a prime number
def p : ℕ := 5

-- Define F_p as the finite field with p elements
def F_p := ZMod p

-- Define the max operation
def max_op (z a : F_p) : F_p := if z > a then z else a

-- Prove that the maximum element z = p-1 satisfies z ○ a = z for all a
example (a : F_p) : max_op (p-1 : F_p) a = (p-1 : F_p) :=
begin
  -- Since p-1 is the maximum element in F_p, max(p-1, a) = p-1
  simp only [max_op],
  -- Since p-1 is the maximum value in F_p, the condition p-1 > a is true for all a
  -- To justify this, we use the fact that a < p (since a is an element of ZMod p)
  apply le_rfl,
end
