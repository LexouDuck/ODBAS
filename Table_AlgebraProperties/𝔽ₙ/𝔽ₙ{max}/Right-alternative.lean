import Mathlib.Data.Nat.Max
import Mathlib.Data.Int.Max

-- Prove the property for natural numbers
theorem max_associativity (a b : ℕ) : max (max a b) a = max b (max a a) :=
by
  -- Simplify both sides to prove they are equal
  -- Note that max a a = a, so we simplify it further
  simp only [max_eq_left (le_max_left a b), max_eq_right (le_max_right a b)]
  -- Use the fact that max a a = a
  exact max_eq_right (le_max_right a b)

-- Prove the property for integers
theorem max_associativity_int (a b : ℤ) : max (max a b) a = max b (max a a) :=
by
  -- Simplify both sides
  simp only [max_eq_left (le_max_left a b), max_eq_right (le_max_right a b)]
  -- Use the fact that max a a = a
  exact max_eq_right (le_max_right a b)

end
