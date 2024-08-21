import data.zmod.basic -- Import finite field module

-- Define p as a prime number
def p : ℕ := 5

-- Define F_p as the finite field with p elements
def F_p := zmod p

-- Max operation on F_p
def max_op (a b : F_p) : F_p := max a b

-- Existence of z such that a ○ z = z
example (a : F_p) (S : set F_p) : ∃ z ∈ S, max_op a z = z :=
begin
  -- Choose the maximum element in S that is greater than or equal to a
  let z := Sup (S ∩ {x | x ≥ a}),
  use z,
  split,
  { 
    -- Proof that z is in S
    sorry 
  },
  { 
    -- Proof that max_op a z = z
    sorry 
  },
end
