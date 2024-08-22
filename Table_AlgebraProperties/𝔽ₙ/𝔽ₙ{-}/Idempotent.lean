import algebra.ring -- Import necessary ring theory libraries

-- Define a ring (or use an existing ring structure)
variables {R : Type} [ring R]

-- Define subtraction operation
def sub (a b : R) : R := a - b

-- Now prove that a - a = 0
lemma sub_self_eq_zero (a : R) : sub a a = 0 :=
begin
  exact sub_self a,
end

-- Now prove that a - a = a implies a = 0
lemma sub_self_eq_a_implies_zero (a : R) : sub a a = a → a = 0 :=
begin
  intro h,
  -- We know a - a = 0
  -- Show a = 0
  have h_eq_zero : sub a a = 0 := sub_self_eq_zero a,
  -- Compare the given condition with our knowledge that a - a = 0
  exact (h.trans h_eq_zero.symm),
end
