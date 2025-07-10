import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

-- Define subtraction on ℕ
def subtract (a b : ℕ) : ℕ := a - b

-- Helper lemma: evaluate subtract 3 2 = 1
lemma subtract_3_2 : subtract 3 2 = 1 := by
  simp [subtract]
  -- 3 - 2 = 1 by definition of Nat.sub
  rfl

-- Helper lemma: evaluate subtract 2 1 = 1
lemma subtract_2_1 : subtract 2 1 = 1 := by
  simp [subtract]
  -- 2 - 1 = 1
  rfl

-- Helper lemma: evaluate subtract 1 1 = 0
lemma subtract_1_1 : subtract 1 1 = 0 := by
  simp [subtract]
  -- 1 - 1 = 0
  rfl

-- Prove subtraction is not associative with explicit values:
-- (3 - 2) - 1 ≠ 3 - (2 - 1)
theorem subtraction_not_associative : 
  subtract (subtract 3 2) 1 ≠ subtract 3 (subtract 2 1) := by
  -- Step 1: rewrite left side using helper lemma
  rw [subtract_3_2]
  -- Now left side is: subtract 1 1
  rw [subtract_1_1]
  -- So left side is 0

  -- Step 2: rewrite right side using helper lemma
  rw [subtract_2_1]
  -- Now right side is: subtract 3 1
  simp [subtract]
  -- Evaluate 3 - 1 = 2
  norm_num

  -- Step 3: conclude 0 ≠ 2
  decide  -- automatically checks 0 ≠ 2

-- Alternatively, prove non-associativity existentially:
theorem subtraction_not_associative_exists : 
  ∃ a b c : ℕ, subtract (subtract a b) c ≠ subtract a (subtract b c) := by
  use 3, 2, 1
  exact subtraction_not_associative
