import Mathlib.Data.Nat.Basic
import Mathlib.Data.Set.Basic

-- Define the min operation
def min_op (a b : ℕ) : ℕ := Nat.min a b

-- Prove that min_op is associative
theorem min_op_associative (a b c : ℕ) : min_op (min_op a b) c = min_op a (min_op b c) :=
begin
  -- Unfold the definition of min_op
  unfold min_op,
  -- Simplify the left-hand side: min(min(a, b), c)
  -- and the right-hand side: min(a, min(b, c))
  -- Both sides will simplify to the minimum of a, b, and c
  rw [Nat.min_assoc a b c],
  -- Using the fact that min is associative
  exact Nat.min_eq_min (Nat.min_le_min_left (Nat.min_le_left a b) (Nat.min_le_left b c))
                       (Nat.min_le_min_right (Nat.min_le_right a b) (Nat.min_le_right b c)),
end
