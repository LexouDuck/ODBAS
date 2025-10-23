import Mathlib.Data.Real.Basic

-- Define the operation max(a, x)
def max_op (a x : ℝ) : ℝ :=
  max a x

-- Lemma to prove
lemma max_eq_max_of_eq {a b c : ℝ} (h : max_op a b = max_op a c) : a ≥ b ∧ a ≥ c ∨ (b = c) :=
by
  -- We start by analyzing the equality of the max values
  cases le_or_gt a b with h1 h1,
  { -- Case 1: a ≥ b
    cases le_or_gt a c with h2 h2,
    { -- Subcase: a ≥ c
      -- If both a ≥ b and a ≥ c, then max_op a b = a and max_op a c = a
      -- Hence, the equality max_op a b = max_op a c holds trivially
      exact Or.inl ⟨h1, h2⟩,
    },
    { -- Subcase: a < c
      -- We know a ≥ b but a < c
      -- So max_op a b = b and max_op a c = c
      -- For the equality max_op a b = max_op a c to hold, b must be equal to c
      exact Or.inr (eq_of_max_eq_max h),
    },
  },
  { -- Case 2: a < b
    cases le_or_gt a c with h2 h2,
    { -- Subcase: a ≥ c
      -- We know a < b but a ≥ c
      -- So max_op a b = b and max_op a c = c
      -- For the equality max_op a b = max_op a c to hold, b must be equal to c
      exact Or.inr (eq_of_max_eq_max h),
    },
    { -- Subcase: a < c
      -- If a < b and a < c, then max_op a b = b and max_op a c = c
      -- Hence, max_op a b = max_op a c if and only if b = c
      exact Or.inr (eq_of_max_eq_max h),
    },
  },


end
