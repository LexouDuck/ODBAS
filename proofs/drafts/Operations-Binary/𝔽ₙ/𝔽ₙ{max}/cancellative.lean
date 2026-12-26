import Mathlib.Data.Nat.Basic

-- Define the max operation
def max (a b : ℕ) : ℕ := if a > b then a else b

-- Test the left-cancellative property
theorem max_left_cancellative (a b c : ℕ) : max a b = max a c → b = c :=
by
  -- Assume max a b = max a c
  intro h,
  
  -- Case analysis on whether a > b or a ≤ b
  by_cases h1 : a > b,
  { -- Case: a > b
    -- max a b = a and max a c = a
    -- Since max a b = max a c, we have a = a
    -- Hence, b = c should be true.
    have h2 : max a b = a := if_pos h1,
    have h3 : max a c = a := if_pos h1,
    -- Substitute to get b = c
    exact eq_of_heq (h2.trans (h3.symm)) },
    
  { -- Case: a ≤ b
    -- max a b = b and max a c = c
    -- Therefore, b = c should be true
    have h2 : max a b = b := if_neg h1,
    have h3 : max a c = c := if_neg h1,
    -- Substitute to get b = c
    exact eq_of_heq (h2.trans (h3.symm)) }
end

-- Test the right-cancellative property
theorem max_right_cancellative (a b c : ℕ) : max b a = max c a → b = c :=
by
  -- Assume max b a = max c a
  intro h,
  
  -- Case analysis on whether a > b or a ≤ b
  by_cases h1 : a > b,
  { -- Case: a > b
    -- max b a = a and max c a = a
    -- Since max b a = max c a, we have a = a
    -- Hence, b = c should be true.
    have h2 : max b a = a := if_pos h1,
    have h3 : max c a = a := if_pos h1,
    -- Substitute to get b = c
    exact eq_of_heq (h2.trans (h3.symm)) },
    
  { -- Case: a ≤ b
    -- max b a = b and max c a = c
    -- Therefore, b = c should be true
    have h2 : max b a = b := if_neg h1,
    have h3 : max c a = c := if_neg h1,
    -- Substitute to get b = c
    exact eq_of_heq (h2.trans (h3.symm)) }
end
