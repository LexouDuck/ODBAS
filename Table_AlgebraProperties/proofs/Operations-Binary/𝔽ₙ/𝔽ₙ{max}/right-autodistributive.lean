import Mathlib.Data.Real.Basic

-- Define the theorem to prove
theorem max_assoc (a b c : ℝ) : (max b c).max a = (max b a).max (max c a) :=
by
  -- Use the max function's properties
  -- We need to show that max(b, max(c, a)) = max(max(b, a), max(c, a))
  
  -- First, rewrite the left-hand side using the definition of max
  simp only [max],
  
  -- Use the properties of the max function
  -- To show the equality of the max expressions
  exact le_antisymm
    (le_trans (le_max_left (max b c) a) (le_max_right b (max c a)))
    (le_trans (le_max_right (max b a) (max c a)) (le_max_left (max c a) a))

end
