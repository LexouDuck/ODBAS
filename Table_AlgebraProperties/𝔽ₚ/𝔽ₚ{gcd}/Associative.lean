import Mathlib.Algebra.Monoid.AddComm

-- Define a lemma to show the equality in Lean
lemma addition_commutative {α : Type*} [AddCommMonoid α] (a b : α) :
  (a + a) + b = a + a :=
begin
  -- Simplify the left-hand side of the equation
  simp only [add_assoc, add_comm, add_left_comm],
  -- The right-hand side is already in the desired form
  exact rfl,
end

-- (a + a) + b = b + (a + a)
lemma addition_associative_commutative {α : Type*} [AddCommMonoid α] (a b : α) :
  (a + a) + b = b + (a + a) :=
begin
  -- Simplify using the commutative property
  exact add_comm ((a + a) + b) (a + a),
end

-- Define a lemma that combines both proofs
lemma addition_lemma {α : Type*} [AddCommMonoid α] (a b : α) :
  (a + a) + b = a + a ∧ (a + a) = b + (a + a) :=
begin
  split,
  -- Prove the first part
  exact addition_commutative a b,
  -- Prove the second part
  exact addition_associative_commutative a b,
end
