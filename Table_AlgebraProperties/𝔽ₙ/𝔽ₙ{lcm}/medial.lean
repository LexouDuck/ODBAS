import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.ModEq

-- Define the operation as addition modulo n
def myOperation (n : ℕ) (a b : ℕ) : ℕ :=
  (a + b) % n

-- Prove the associative property for addition modulo n
theorem myOperationAssociative (n a b c d : ℕ) :
  myOperation n (myOperation n a b) (myOperation n c d) =
  myOperation n (myOperation n a c) (myOperation n b d) := by
  -- Use let to abbreviate the operation
  let op := myOperation n

  -- Rewriting the expression using mod properties
  calc
    op (op a b) (op c d) 
        = ((a + b) % n + (c + d) % n) % n := by 
          rw [op, op, op, op, Nat.add_mod, Nat.add_mod, Nat.add_mod] 
          ring
    _   = ((a + c) % n + (b + d) % n) % n := by 
          rw [Nat.add_comm (c + d), Nat.add_comm b c]
          simp [Nat.add_mod, Nat.add_mod]
    _   = op (op a c) (op b d) := by
          rw [op, op, op, op]
          ring

end
