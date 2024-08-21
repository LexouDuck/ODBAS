import data.zmod.basic -- Import finite field module

-- Define p as a prime number
def p : ℕ := 5

-- Define F_p as the finite field with p elements
def F_p := zmod p

-- Define the max operation
def max_op (z a : F_p) : F_p := max z a

-- Prove that the maximum element z = p-1 satisfies z ○ a = z for all a
example (a : F_p) : max_op (p-1 : F_p) a = (p-1 : F_p) :=
begin
  -- Since p-1 is the maximum element in F_p, max(p-1, a) = p-1
  apply max_eq_left,
  exact le_of_lt (show a.val < p, by exact a.val_lt_p),
end
