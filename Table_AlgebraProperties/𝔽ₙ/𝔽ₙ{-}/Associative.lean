-- Define the subtraction operation
def subtract (a b : ℕ) : ℕ := a - b

-- Check if subtraction is associative
theorem subtraction_not_associative (a b c : ℕ) :
  (subtract (subtract a b) c) ≠ subtract (subtract a b) c :=
begin
  -- Simplify the expressions
  have left_side : subtract (subtract a b) c = a - b - c,
  { refl },
  have right_side : subtract a (subtract b c) = a - (b - c),
  { refl },

  -- Prove that a - b - c ≠ a - (b - c)
  -- For this we will use a specific counterexample
  have counterexample : (a - (b - c)) ≠ (a - b - c),
  {
    -- Let a = 3, b = 2, c = 1
    let a := 3,
    let b := 2,
    let c := 1,

    -- Compute both sides
    have lhs : subtract (subtract a b) c = 3 - 2 - 1 = 0,
    { refl },
    have rhs : subtract a (subtract b c) = 3 - (2 - 1) = 3 - 1 = 2,
    { refl },

    -- Show they are not equal
    exact ne_of_lt (nat.lt_succ_self 0),
  },

  -- Use the counterexample to prove the theorem
  exact counterexample,
end
