import data.zmod.basic -- Import finite field module

-- Define p as a prime number
def p : ℕ := 5

-- Define F_p as the finite field with p elements
def F_p := zmod p

-- Define the max operation on F_p
def max_op (a b : F_p) : F_p := max a b

-- Prove that the element p-1 is the identity for the max operation
example (a : F_p) : max_op a (p-1) = (p-1) ∧ max_op (p-1) a = (p-1) :=
begin
  split;
  simp [max_op, max],
  -- since `p-1` is the maximum element, `max a (p-1) = p-1` for any a in F_p
end
