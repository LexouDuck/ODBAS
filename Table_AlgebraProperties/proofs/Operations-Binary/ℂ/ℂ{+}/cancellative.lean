import Mathlib.Data.Complex.Basic

theorem complex_addition_cancellative : ∀ a b c : ℂ, a + b = a + c → b = c := by
  intro a b c h

  have h' : -a + (a + b) = -a + (a + c) := by rw [h]
  have h'' : (-a + a) + b = (-a + a) + c := by rw [Complex.add_assoc, Complex.add_assoc, h']

  have h''' : 0 + b = 0 + c := by rw [Complex.neg_add_self, Complex.neg_add_self, h'']
  have h'''' : b = c := by rw [Complex.zero_add, Complex.zero_add, h''']
  exact h''''

theorem complex_addition_cancellative_right : ∀ a b c : ℂ, a + c = b + c → a = b := by
  intro a b c h
 
  have h' : a + c + -c = b + c + -c := by rw [h]
  
  have h'' : a + (c + -c) = b + (c + -c) := by rw [Complex.add_assoc, Complex.add_assoc, h']
  
  have h''' : a + 0 = b + 0 := by rw [Complex.add_right_neg, Complex.add_right_neg, h'']
  
  have h'''' : a = b := by rw [Complex.add_zero, Complex.add_zero, h''']
  exact h''''


theorem complex_addition_associative (a b c : ℂ) : (a + b) + c = a + (b + c) := by
  exact Complex.add_assoc a b c -- Complex addition is associative.

-- Therefore, (a + b) + b = a + (b + b) holds for all a, b ∈ ℂ because of associativity.

theorem complex_addition_associative2 (a b c : ℂ) : (a + b) + c = a + (b + c) := by
  exact Complex.add_assoc a b c -- Complex addition is associative.
