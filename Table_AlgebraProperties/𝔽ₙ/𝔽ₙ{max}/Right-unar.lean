import Mathlib.Data.Nat.Basic

-- Define the max function for natural numbers
def max (x y : ℕ) : ℕ := if x ≤ y then y else x

-- Define the statement we want to prove
theorem max_eq_max_iff (b c a : ℕ) : 
  max b a = max c a ↔ (b = c ∨ a ≥ max b c) :=
by
  -- Split the proof into two directions
  split,

  -- Forward direction: If max b a = max c a, show b = c ∨ a ≥ max b c
  { intro h,
    -- Case analysis on a
    by_cases hba : a ≥ b,
    -- If a ≥ b, then max b a = a, so max b a = max c a if and only if a = max c a
    { by_cases hca : a ≥ c,
      -- If a ≥ c, then max c a = a, so max b a = max c a if and only if a = a
      { exact Or.inr hca },
      -- If a < c, then max c a = c, so max b a = c if and only if b = c
      { exact Or.inl (eq_of_max_eq_max_of_lt h (lt_of_le_of_lt hba hca)) } },
    -- If a < b, then max b a = b, so max b a = max c a if and only if b = max c a
    { by_cases hca : a ≥ c,
      -- If a ≥ c, then max c a = a, so max b a = a if and only if b = a
      { exact Or.inr hca },
      -- If a < c, then max c a = c, so max b a = c if and only if b = c
      { exact Or.inl (eq_of_max_eq_max_of_lt h (lt_of_le_of_lt (le_of_lt h) hca)) } } },

  -- Reverse direction: If b = c ∨ a ≥ max b c, show max b a = max c a
  { intro h,
    cases h,
    -- Case 1: b = c
    { rw h,
      refl },
    -- Case 2: a ≥ max b c
    { exact max_eq_of_ge (le_of_not_gt (not_lt.mp h)) } },

end
