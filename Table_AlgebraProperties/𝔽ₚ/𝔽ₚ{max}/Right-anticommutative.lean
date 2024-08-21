import data.zmod.basic -- Import finite field module
import tactic -- Import tactics for proof

-- Define p as a prime number (e.g., p = 5)
def p : ℕ := 5

-- Define F_p as the finite field with p elements
def F_p := zmod p

-- Define a max operation for F_p
def max_fp (a b : F_p) : F_p :=
if a.val ≥ b.val then a else b

-- Example to show max_fp behavior
example (a b : F_p) : F_p := max_fp a b

-- Define the inverse operation in F_p
def inverse_fp (a : F_p) : F_p := a⁻¹

-- Define the operation a ○ b = max(a, b)
def op (a b : F_p) : F_p := max_fp a b

-- Check if a ○ b = b⁻¹ ○ a holds
example (a b : F_p) : op a b = op (inverse_fp b) a :=
begin
  unfold op max_fp inverse_fp,
  split_ifs,
  -- Case 1: a.val ≥ b.val and (b⁻¹).val ≥ a.val
  -- This case generally doesn't hold unless specific conditions apply
  sorry,
end
