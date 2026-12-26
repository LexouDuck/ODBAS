import Mathlib.Data.Complex.Basic

theorem complex_addition_cancellative_left : ∀ a b c : ℂ, b + a = c + a → b = c := by
  intro a b c h
  
  have h' : b + a + -a = c + a + -a := by rw [h]

  have h'' : b + (a + -a) = c + (a + -a) := by rw [Complex.add_assoc, Complex.add_assoc, h']
  -- Use that a + -a = 0.
  have h''' : b + 0 = c + 0 := by rw [Complex.add_right_neg, Complex.add_right_neg, h'']
  -- Use that x + 0 = x.
  have h'''' : b = c := by rw [Complex.add_zero, Complex.add_zero, h''']
  exact h''''


theorem complex_addition_associative_ab (a b : ℂ) : (a + b) + b = a + (b + b) := by
  rw [Complex.add_assoc]

theorem complex_addition_associative_abc (a b c : ℂ) : (a + b) + c = a + (b + c) := by
  exact Complex.add_assoc a b c
