import Mathlib.Data.Nat.Max

-- Define the property
theorem max_property (a b c : ℕ) : max a (max b c) = max (max a b) (max a c) :=
by
  -- By definition of `max`, the following equivalence holds:
  -- `max a (max b c)` is the maximum of `a` and the maximum of `b` and `c`.
  -- `max (max a b) (max a c)` is the maximum of the maximum of `a` and `b`, and the maximum of `a` and `c`.

  -- We use the properties of the max function to prove the theorem.
  have H1 : max (max a b) c = max a (max b c),
  { apply le_antisymm,
    -- Prove `max (max a b) c ≤ max a (max b c)`
    exact le_max_of_le_left (le_max_left a c) (le_max_left b c),
    -- Prove `max a (max b c) ≤ max (max a b) c`
    exact le_max_of_le_right (le_max_right a b) (le_max_right a c), },

  -- Now we use `H1` to prove the theorem
  exact H1,
