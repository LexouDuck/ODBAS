import Mathlib.Data.Nat.Min -- Importing min operations from Mathlib
import Mathlib.Algebra.Group.Defs -- Importing basic group definitions

-- Define the operation as the minimum
def min_op (a b : ℕ) := Nat.min a b

-- Proof that the operation is commutative
lemma min_op_comm (a b : ℕ) : min_op a b = min_op b a :=
begin
  -- Unfold the definition of min_op
  unfold min_op,
  -- Use the commutativity of min
  exact Nat.min_comm a b,
end

-- Define the 'inverse' of an element under min_op as the element itself
def min_inv (b : ℕ) := b

-- Proof that a ∘ b = b⁻¹ ∘ a under the min operation
theorem min_op_eq_inv_op (a b : ℕ) : min_op a b = min_op (min_inv b) a :=
begin
  -- Unfold the definitions of min_op and min_inv
  unfold min_op min_inv,
  -- Use the commutativity of min
  exact Nat.min_comm a b,
end
