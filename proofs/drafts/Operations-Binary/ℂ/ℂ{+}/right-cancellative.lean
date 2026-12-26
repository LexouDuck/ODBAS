import Mathlib.Data.Complex.Basic

theorem complex_addition_cancellative_right : ∀ a b c : ℂ, a + b = a + c → b = c := by
  intro a b c h
  -- We want to show b = c, given a + b = a + c.
  -- Add -a to both sides on the left.
  have h' : -a + (a + b) = -a + (a + c) := by rw [h]
  -- Use associativity.
  have h'' : (-a + a) + b = (-a + a) + c := by rw [Complex.add_assoc, Complex.add_assoc, h']
  -- Use that -a + a = 0.
  have h''' : 0 + b = 0 + c := by rw [Complex.neg_add_self, Complex.neg_add_self, h'']
  -- Use that 0 + x = x.
  have h'''' : b = c := by rw [Complex.zero_add, Complex.zero_add, h''']
  exact h''''

theorem complex_addition_associative_ab (a b : ℂ) : (a + b) + b = a + (b + b) := by
  rw [Complex.add_assoc]

theorem complex_addition_associative_abc (a b c : ℂ) : (a + b) + c = a + (b + c) := by
  exact Complex.add_assoc a b c
