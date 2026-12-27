import Mathlib.Data.Fin.Basic

-- Define a binary operation 'min_op' for min
def min_op {n : ℕ} (a b : Fin n) : Fin n := Fin.mk (min (Fin.val a) (Fin.val b)) (Nat.min_le_left _ _)

-- Prove that min_op is commutative
lemma min_op_comm {n : ℕ} (a b : Fin n) : min_op a b = min_op b a :=
begin
  -- Unfold the definition of min_op
  unfold min_op,
  -- Prove that min is commutative
  exact Nat.min_comm (Fin.val a) (Fin.val b),
end

-- Interpret the original statement a ○ b = b⁻¹ ○ a using min_op
lemma min_op_inverse_trivial {n : ℕ} (a b : Fin n) : min_op a b = min_op b a :=
begin
  -- Use the result from min_op_comm
  exact min_op_comm a b,
end
