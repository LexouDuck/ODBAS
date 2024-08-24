import Mathlib.Algebra.Group.Basic 

variables {α : Type} (circ : α → α → α)

-- Here, we assume `circ` is associative
structure AssociativeOp :=
(assoc : ∀ a b c : α, circ (circ a b) c = circ a (circ b c))

instance : AssociativeOp (circ := circ) :=
{ assoc := λ a b c, by simp [circ] }

-- Now prove the equality (a ○ b) ○ (a ○ a) = a ○ (b ○ (a ○ a))
lemma equality (a b : α) : circ (circ a b) (circ a a) = circ a (circ b (circ a a)) :=
begin
  exact AssociativeOp.assoc a b (circ a a),
end
