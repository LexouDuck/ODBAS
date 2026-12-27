import Mathlib.Data.Complex.Basic

theorem complex_subtraction_not_invertible_right : ¬ (∀ a b : ℂ, (a - b) - b = a) := by
  push_neg  
  use 1, 1    -- Provide a counterexample: a = 1, b = 1
  have h : ((1 : ℂ) - 1) - 1 = 1 := by 
    norm_num
  intro h'   --Assumed equality
  simp at h'  --Simplify
  norm_num at h' --Evaluate arithmetic operations
  linarith  --Conclude there are conflict of numerical values

theorem complex_subtraction_associative (a b c : ℂ) : (a - b) - c = a - (b + c) := by
  rw [Complex.sub_sub] -- rewrite using library


-- (a - b) - b = a - (b + b)  and  (a - b) - c = a - (b + c)

--Prove that (a - b) - b = a - (b + b) for all a, b ∈ ℂ.  
theorem complex_subtraction_associative_ab (a b : ℂ) : (a - b) - b = a - (b + b) := by
  rw [Complex.sub_sub]  --Apply the definition from the library

--Prove that (a - b) - c = a - (b + c) for all a, b, c ∈ ℂ.  
theorem complex_subtraction_associative_abc (a b c : ℂ) : (a - b) - c = a - (b + c) := by
  rw [Complex.sub_sub] 
