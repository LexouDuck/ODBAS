import Mathlib.Tactic


 def Complex := ℂ

 def sub (a b : Complex) : Complex := a - b

 -- Medial property with two variables: (a - b) - b = a - (b - b)
 theorem medial_property_two_vars (a b : Complex) : sub (sub a b) b = sub a (sub b b) := by
   simp [sub]
   ring

 -- Medial property with three variables: (a - b) - c = a - (b - c)
 theorem medial_property_three_vars_counterexample (a b c : Complex) (h : (a - b) - c = a - (b - c)) : False := by
   have h1 : a - b - c = a - b + c := by rw [sub_eq_add_neg, neg_neg] at h; exact h
   have h2 : - c = c := sub_eq_add_neg_cancel a b h1
   have h3 : 2 * c = 0 := by rw [← add_self_eq_zero]; rw [← mul_two] at h2; assumption
   have h4 : c = 0 := by exact eq_zero_of_mul_eq_zero_left (by norm_num) h3
 

 
 example : ¬∀ (a b c : Complex), (a - b) - c = a - (b - c) := by
   intro h
   push_neg at h
   use 0, 0, 1
   simp at h
   exact one_ne_zero

 
 example : ¬∀ (a b c : Complex), (a - b) - c = a - (b - c) := by
  intro h
  have h' := h 0 0 1
  simp at h'
  have h'' : (-1:Complex) = 1 := h'
  have h''' : 2 = 0 := add_eq_zero_iff_eq_neg.mpr h''
  norm_num at h''' -- This leads to a contradiction since 2 ≠ 0 in Complex.
