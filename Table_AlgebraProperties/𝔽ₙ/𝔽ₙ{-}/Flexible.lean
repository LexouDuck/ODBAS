import Mathlib.Algebra.Group.Defs

-- Define a subtraction operation in Lean
def sub (a b : ℕ) : ℕ := a - b

-- Prove whether (a - b) - a = a - (b - a) holds
theorem sub_sub_eq_sub_sub (a b : ℕ) : (a - b) - a = a - (b - a) := by
  -- Simplify the expression by cases to demonstrate it doesn't hold in general
  cases le_or_lt b a with
  | inl h =>
    -- Case 1: b ≤ a
    rw [Nat.sub_sub_self h]
    rw [Nat.sub_eq_zero_of_le (Nat.le_sub_right_of_add_le (Nat.add_le_add_right h a))]
    simp
  | inr h =>
    -- Case 2: b > a
    have h' : (a - b) = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt h)
    rw [h', zero_sub]
    have h'' : (b - a) = b - a := rfl
    rw [h'']
    simp

end
