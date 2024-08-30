import Mathlib.Data.Nat.Basic

-- Define the operation as the minimum
def min_op (a b : ℕ) := min a b

-- Since `min` is a commutative operation, `min a b` = `min b a`
lemma min_op_comm (a b : ℕ) : min_op a b = min_op b a := by
  unfold min_op -- unfold the definition of min_op
  exact min_comm a b -- use the commutativity of min

-- Since the "inverse" of an element under `min_op` is the element itself in this context,
-- we want to show that a ∘ b = b ∘ a
theorem min_op_eq_inv_op (a b : ℕ) : min_op a b = min_op b a := by
  exact min_op_comm a b -- apply the commutativity lemma

end
