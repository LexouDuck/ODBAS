import Mathlib.Data.Complex.Basic


 def sub (a b : ℂ) : ℂ := a - b

 example (a b : ℂ) : sub a b = sub b a := by
   simp [sub]
   ring


 example : ¬ (∀ a b : ℂ, sub a b = sub b a) := by
   intro h -- Assume that for all a b, a - b = b - a
   have h1 := h 1 0 -- Apply it to 1 and 0
   simp [sub] at h1
   norm_num at h1
   exact h1


 -- Check if (a * b) * b = a * (b * b) holds
 example (a b : ℂ) : sub (sub a b) b = sub a (sub b b) := by
   simp [sub] -- Use simplification to expand the definition of sub
   ring -- Use the ring tactic to simplify the expression

 -- This shows that (a - b) - b = a - (b - b) is generally *not* true.
 -- For example, if a = 0 and b = 1, then
 -- (0 - 1) - 1 = -1 - 1 = -2
 -- 0 - (1 - 1) = 0 - 0 = 0

 -- Check if (a * b) * c = a * (b * c) holds
 example (a b c : ℂ) : sub (sub a b) c = sub a (sub b c) := by
   simp [sub] -- Use simplification to expand the definition of sub
   ring

 -- This shows that (a - b) - c = a - (b - c) is generally *not* true.
 -- For example, if a = 0, b = 1, and c = 1, then
 -- (0 - 1) - 1 = -1 - 1 = -2
 -- 0 - (1 - 1) = 0 - 0 = 0
