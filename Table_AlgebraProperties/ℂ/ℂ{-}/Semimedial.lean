import Mathlib.Tactic

 def Complex := ℂ

 def sub (a b : Complex) : Complex := a - b

 -- Medial property with two variables: (a - b) - b = a - (b - b)
 theorem medial_property_two_vars (a b : Complex) : sub (sub a b) b = sub a (sub b b) := by
   simp [sub]
   ring

 -- Medial property with three variables: (a - b) - c = a - (b - c)
 example : ¬∀ (a b c : Complex), (a - b) - c = a - (b - c) := by
   intro h
   push_neg at h
   use 0, 0, 1
   simp at h
   exact one_ne_zero
