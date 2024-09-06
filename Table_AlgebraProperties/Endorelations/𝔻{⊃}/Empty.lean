variable {α : Type}  -- α is the type over which sets are built (e.g., natural numbers, real numbers)
def Set := Set α  -- `Set α` is a set of elements of type `α` in Lean 4

def proper_superset (a b : Set α) : Prop := b ⊂ a  -- `⊂` is the proper subset relation in Lean

-- Negation of proper superset (¬(a ⊃ b))
def not_proper_superset (a b : Set α) : Prop := ¬ proper_superset a b

-- Example sets
variable (a b c : Set α)

example : not_proper_superset a a :=
by
  unfold not_proper_superset proper_superset  -- Unfold the definitions
  intro h  -- Assume a ⊃ a
  have h_eq : a = a := rfl  -- a is equal to a
  contradiction  -- This leads to a contradiction

-- Proving the negation of a proper superset when a is not a superset of b
example (h : b ⊈ a) : not_proper_superset a b :=
by
  unfold not_proper_superset proper_superset  -- Unfold the definitions
  intro h_sup
  contradiction  -- The assumption leads to a contradiction with h

end
