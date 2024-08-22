import algebra.group.basic

(α : Type*) :=
(op : α → α → α)

--  {α : Type*} [commutative_semigroup α] : commutative (MyOp α).op :=
begin
  intros a b,
  exact commutative_semigroup.comm,
end

-- Check the equality for commutative operations
theorem op_commutative {α : Type*} [commutative_semigroup α] (a b : α) :
  (MyOp.op a a) * b = b * (MyOp.op a a) :=
begin

  -- Using the commutativity of multiplication:
  exact commutative_semigroup.comm (MyOp.op a a) b,
end

end MyOp

