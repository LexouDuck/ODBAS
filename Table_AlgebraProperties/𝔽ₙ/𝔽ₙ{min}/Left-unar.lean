import Mathlib.Data.Real.Basic

-- The operation min on real numbers (can be generalized to any ordered type)
def min_op (a b : ℝ) : ℝ := min a b

-- Proof that min_op a b = min_op a c (with min_op = min) holds if and only if the discussed conditions are met
theorem min_eq_iff {a b c : ℝ} : min_op a b = min_op a c ↔ (a ≤ b ∧ a ≤ c) ∨ (b = c) :=
begin
  -- Unfold the definition of min_op
  unfold min_op,

  -- Split the proof into the two directions of the bi-conditional
  split,

  { -- Forward direction: min a b = min a c → (a ≤ b ∧ a ≤ c) ∨ (b = c)
    intro h,
    by_cases h₁ : a ≤ b,
    { -- Case: a ≤ b
      by_cases h₂ : a ≤ c,
      { -- Subcase: a ≤ c
        left, -- This means (a ≤ b ∧ a ≤ c)
        exact ⟨h₁, h₂⟩, -- Prove (a ≤ b ∧ a ≤ c)
      },
      { -- Subcase: ¬(a ≤ c) i.e., c < a
        right, -- This means (b = c)
        rw min_eq_right h₁ at h, -- Since a ≤ b, min a b = a
        rw min_eq_left (le_of_not_le h₂) at h, -- Since c < a, min a c = c
        exact h, -- Now we have b = c
      }
    },
    { -- Case: ¬(a ≤ b) i.e., b < a
      by_cases h₂ : a ≤ c,
      { -- Subcase: a ≤ c
        right, -- This means (b = c)
        rw min_eq_left (le_of_not_le h₁) at h, -- Since b < a, min a b = b
        rw min_eq_right h₂ at h, -- Since a ≤ c, min a c = a
        exact h.symm, -- Now we have c = b
      },
      { -- Subcase: ¬(a ≤ c) i.e., c < a
        left, -- This means (a ≤ b ∧ a ≤ c)
        rw min_eq_left (le_of_not_le h₁) at h, -- Since b < a, min a b = b
        rw min_eq_left (le_of_not_le h₂) at h, -- Since c < a, min a c = c
        exact ⟨le_of_not_le h₁, le_of_not_le h₂⟩, -- Prove (a ≤ b ∧ a ≤ c)
      }
    }
  },

  { -- Backward direction: (a ≤ b ∧ a ≤ c) ∨ (b = c) → min a b = min a c
    intro h,
    cases h,
    { -- Case: (a ≤ b ∧ a ≤ c)
      rw min_eq_right h.1, -- Since a ≤ b, min a b = a
      rw min_eq_right h.2, -- Since a ≤ c, min a c = a
    },
    { -- Case: (b = c)
      rw h, -- Just replace b with c
    }
  }
end
