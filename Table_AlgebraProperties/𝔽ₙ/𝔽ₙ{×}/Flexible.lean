import Mathlib.Algebra.Group.Defs

-- Define a structure with an associative binary operation
structure MyAlgebra (α : Type*) :=
  (op : α → α → α)
  (assoc : ∀ a b c : α, op (op a b) c = op a (op b c))

-- Define some notation for the operation
infixl:70 " ∘ " := MyAlgebra.op

-- Define the algebraic structure instance
variables {α : Type*} (M : MyAlgebra α)

-- Prove the property (a ∘ b) ∘ a = a ∘ (b ∘ a)
theorem example_theorem (a b : α) : (a ∘ b) ∘ a = a ∘ (b ∘ a) :=
begin
  -- Use associativity of the operation
  have h1 : (a ∘ b) ∘ a = a ∘ (b ∘ a),
  { apply M.assoc, },
  -- Apply associativity twice
  exact h1,
end
