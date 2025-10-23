import Mathlib.Data.Nat.Max

-- Define commutativity of max for natural numbers
theorem max_comm (a b : ℕ) : max a b = max b a :=
  Nat.max_comm a b

-- Define associativity of max for natural numbers
theorem max_assoc (a b c : ℕ) : max (max a b) c = max a (max b c) :=
  Nat.max_assoc a b c

end
