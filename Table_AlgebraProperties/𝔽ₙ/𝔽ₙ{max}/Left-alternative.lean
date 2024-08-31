import Mathlib.Data.Nat.Max

-- Define the max operation as a binary operation.
def max_op (a b : ℕ) : ℕ := max a b

-- Prove that the max operation is associative.
theorem max_op_assoc (a b c : ℕ) : max_op (max_op a b) c = max_op a (max_op b c) :=
by
  -- Unfold the definition of max_op.
  unfold max_op,
  
  -- Prove that max (max a b) c = max a (max b c).
  exact le_antisymm
    (le_max_of_le_left (le_max_of_le_left (le_refl c) (le_max_left a b)))
    (le_max_of_le_right (le_max_of_le_right (le_refl c) (le_max_right a b)))

end
