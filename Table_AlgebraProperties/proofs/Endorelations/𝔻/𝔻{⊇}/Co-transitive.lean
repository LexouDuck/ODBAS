import data.set.basic -- For basic set theory operations

-- Define the set D as a type
def D : Type := ℕ

-- Define the superset relation
def superset (a b : D) : Prop := a ≥ b

-- Example: Show that the co-transitive property does not hold
theorem co_transitivity_failure : ∃ (a b c : D), superset a c ∧ ¬(superset a b) ∧ ¬(superset b c) :=
begin
  -- Choose specific values for a, b, and c
  use (3 : D), use (2 : D), use (1 : D),
  -- Show that a = 3, b = 2, c = 1 satisfies the conditions
  split,
  -- a = 3 is a superset of c = 1
  exact le_refl 3,
  split,
  -- a = 3 is not a superset of b = 2
  exact not_le_of_gt (nat.lt_of_lt_of_le (nat.lt_add_one 2) (le_of_lt (nat.lt_succ_self 2))),
  -- b = 2 is not a superset of c = 1
  exact not_le_of_gt (nat.lt_of_lt_of_le (nat.lt_add_one 1) (le_of_lt (nat.lt_succ_self 1))),
end
