import Mathlib.Data.Complex.Basic


--Prove addition is divisible for complex numbers
theorem complex_addition_divisible : ∀ (x : ℂ) (n : ℕ), n > 0 → ∃ (y : ℂ), n • y = x := by
  intro x n h_pos
  -- We want to find a y such that n • y = x
  -- Choose y = x / n (as a complex number).
  let y := x / n
  use y
  -- Show that n • (x / n) = x
  have h_mul : (n : ℂ) * y = x := by
    rw [Complex.mul_div_cancel' x]
    norm_cast
    exact h_pos

  exact h_mul
theorem complex_addition_associative_ab (a b : ℂ) : (a + b) + b = a + (b + b) := by
  rw [Complex.add_assoc]

theorem complex_addition_associative_abc (a b c : ℂ) : (a + b) + c = a + (b + c) := by
  exact Complex.add_assoc a b c

left-divisible

import Mathlib.Data.Complex.Basic

-- The expressions (a + b) + b = a + (b + b) and (a + b) + c = a + (b + c) point towards associativity.

theorem complex_addition_left_divisible : ∀ (a b : ℂ) (n : ℕ), n > 0 → ∃ (y : ℂ), (n • y)+b = a := by
  intro a b n h_pos
  let y := (a - b) / n -- n•y=a-b
  use y
  -- To show that n • y + b = a
  have h_mul : (n : ℂ) * y = a - b := by
    rw [Complex.mul_div_cancel' (a - b)]
    norm_cast
    exact h_pos
  rw [h_mul]
  simp
  ring
