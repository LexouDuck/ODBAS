import Mathlib.Data.Rat.Basic


(a * b) * b = a * (b * b) for all a, b ∈ ℚ?
Additionally, does the unar property hold for a, b, c ∈ ℚ i.e.
(a * b) * c = a * (b * c)?
-/

-- First, we show (a * b) * b = a * (b * b) for all a, b ∈ ℚ.
example (a b : ℚ) : (a * b) * b = a * (b * b) := by
  calc
    (a * b) * b = a * (b * b) := mul_assoc a b b


-- Now, we show (a * b) * c = a * (b * c) for all a, b, c ∈ ℚ. This is the associativity property.
example (a b c : ℚ) : (a * b) * c = a * (b * c) := by
  exact mul_assoc a b c
