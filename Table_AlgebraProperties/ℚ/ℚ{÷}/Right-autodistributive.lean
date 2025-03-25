import Mathlib.Data.Rat.Basic

 variable (a b c : ℚ)

 -- The right autodistributive property we want to check:
 -- a / (b / c) = (a / b) / (a / c)
 -- which is equivalent to:
 -- a / (b / b) = (a / b) / (a / b) when c = b


 example : a / (b / c) = (a / b) / (c / b) := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]
    rw [Rat.mul_def, Rat.mul_def]
    ring

 def right_autodistributive (a b c : ℚ) : Bool :=
   a / (b / c) = (a / b) / (c / b)

 example : right_autodistributive 1 2 3 = false := by
   unfold right_autodistributive
   have h1 : (1 : ℚ) / 2 = 1 / 2 := rfl
   have h2 : (1 : ℚ) / 3 = 1 / 3 := rfl
   have h3 : (1 / 2 : ℚ) / (3 / 2 : ℚ) = 1 / 3 := by
     simp [Rat.div_def, Rat.mul_def]
     ring
   have h4 : (2 / 3 : ℚ) * (3 / 2 : ℚ) = 1 := by
     simp [Rat.div_def, Rat.mul_def, Rat.inv_def]
     ring
   have h5 : 1 / (2 / 3 : ℚ) = 3 / 2 := by
     simp [Rat.div_def, Rat.mul_def, Rat.inv_def]
     ring
   have h6 : (1 / 2 : ℚ) / (1 / 3 : ℚ) = 3 / 2 := by
      simp [Rat.div_def, Rat.mul_def, Rat.inv_def]
      ring
   have h7 : 1 / (2 / 3 : ℚ) ≠ ((1 : ℚ) / 2) / ((3 : ℚ) / 2) := by
     have h8 : 1 / (2 / 3 : ℚ) = 3 / 2 := by
       simp [Rat.div_def, Rat.mul_def, Rat.inv_def]
       ring
     have h9 : ((1 : ℚ) / 2) / ((3 : ℚ) / 2) = 1 / 3 := by
        simp [Rat.div_def, Rat.mul_def, Rat.inv_def]
        ring
     exact Rat.ne_of_num_ne_num (by norm_num) (by norm_num)
   exact h7

 def right_autodistributive_special (a b : ℚ) : Bool :=
   a / (b / b) = (a / b) / (b / b)

 -- Counterexample: a = 1, b = 2. Then 1 / (2 / 2) = 1, and (1 / 2) / (2 / 2) = 1/2

 example : right_autodistributive_special 1 2 = false := by
   unfold right_autodistributive_special
   have h1 : (1 : ℚ) / 2 = 1 / 2 := rfl
   have h2 : (2 : ℚ) / 2 = 1 := by
     simp [Rat.div_def, Rat.mul_def, Rat.inv_def]
     ring
   have h3 : (1 / 2 : ℚ) / 1 = 1 / 2 := by
     simp [Rat.div_def, Rat.mul_def, Rat.inv_def]
     ring
   have h4 : 1 / (2 / 2 : ℚ) = 1 := by
     simp [Rat.div_def, Rat.mul_def, Rat.inv_def]
     ring
   have h5 : 1 / (2 / 2 : ℚ) ≠ ((1 : ℚ) / 2) / ((2 : ℚ) / 2) := by
     have h6 : 1 / (2 / 2 : ℚ) = 1 := by
       simp [Rat.div_def, Rat.mul_def, Rat.inv_def]
       ring
     have h7 : ((1 : ℚ) / 2) / ((2 : ℚ) / 2) = 1 / 2 := by
       simp [Rat.div_def, Rat.mul_def, Rat.inv_def]
       ring
     exact Rat.ne_of_num_ne_num (by norm_num) (by norm_num)
   exact h5
