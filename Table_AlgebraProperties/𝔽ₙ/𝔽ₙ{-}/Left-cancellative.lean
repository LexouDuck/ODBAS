import Mathlib.Data.Int.Basic

-- Define the theorem for integers
theorem subtraction_implication {a b c : ℤ} : (a - b = a - c) → (b = c) := by
  -- Assume a - b = a - c
  intro h
  -- Add b to both sides to isolate terms involving c
  have add_b : (a - b) + b = (a - c) + b := by rw [h]
  -- Simplify to get a = (a - c) + b
  simp only [sub_add_cancel] at add_b
  -- Add c to both sides to isolate b
  have add_c : (a - c) + c = (a - b) + c := by rw [add_b]
  -- Simplify to get b = c
  simp only [sub_add_cancel] at add_c
  exact add_c

end
