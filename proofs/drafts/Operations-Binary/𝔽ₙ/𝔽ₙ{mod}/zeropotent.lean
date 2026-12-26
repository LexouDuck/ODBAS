import Mathlib.Algebra.Group.Basic

-- Define a structure for an operation
structure (α : Type*) :=
(op : α → α → α)

theorem op_commutative {α : Type*} [CommSemigroup α] (op : MyOp α) (a b : α) :
  (op.op a a) * b = b * (op.op a a) :=
begin
  -- Using the commutativity of multiplication
  exact CommSemigroup.comm (op.op a a) b,
end
