import Mathlib.Data.Rat.Basic

 variable (a b c : ℚ)

 -- (a / b) / c = a / (b / c)
 -- which is equivalent to:
 -- (a / b) / b = a / (b / b) when c = b

 -- Prove the general left autodistributive property for division over rationals.
 example : (a / b) / c = a / (b * c) := by
   rw [Rat.div_def, Rat.div_def, Rat.mul_def]
   rw [Rat.mul_inv_eq_div, Rat.mul_inv_eq_div]
   rw [div_eq_mul_inv, div_eq_mul_inv]
   ring
   --ring

 def left_autodistributive (a b c : ℚ) : Bool :=
   (a / b) / c = a / (b * c)

 example : left_autodistributive 1 2 3 = false := by
   unfold left_autodistributive
   have h1 : (1 : ℚ) / 2 = 1 / 2 := rfl
   have h2 : (1 / 2) / 3 = 1 / 6 := by
     simp [Rat.div_def, Rat.mul_def]
     rw [Rat.mul_one]
   have h3 : (2 : ℚ) * 3 = 6 := by
      simp [Rat.mul_def]
   have h4 : 1 / (2 * 3 : ℚ) = 1 / 6 := by
     simp [Rat.mul_def]
     ring
   have h5 : 2 * 3 = 6 := by ring
   have h6 : (1 : ℚ) / (2 * 3) = 1 / 6 := by simp [Rat.mul_def, Rat.inv_def, h5]
   have h7 : ((1 : ℚ) / 2) / 3 = 1 / 6 := by simp [h1, Rat.div_def, Rat.inv_def, Rat.mul_def]
   have h8 : 1 / (2 / 3 : ℚ) = 3 / 2 := by simp [Rat.div_def, Rat.mul_def]
   have h9 : 2 / 3 * 3 / 1 = 6 / 3 := by simp [Rat.mul_def]
   have h10 : 1 / (2 / 3 : ℚ) ≠ ((1 : ℚ) / 2) / 3 := by
      have h11 : (1:ℚ) / (2 / 3 : ℚ) = 3 / 2 := by simp [Rat.div_def, Rat.mul_def]
      have h12 : ((1:ℚ) / 2) / 3 = 1 / 6 := by simp [Rat.div_def, Rat.mul_def]
      exact Rat.ne_of_num_ne_num (by norm_num) (by norm_num)
   exact h10


 -- The property (a / b) / b = a / (b / b)
 -- does not generally hold either.
 --  (a / b) / b = a / (b * b), but b/b = 1 so a / (b / b) = a / 1 = a
 -- (a / b) / b = a / b^2

 def left_autodistributive_special (a b : ℚ) : Bool :=
   (a / b) / b = a / (b * b)

 -- Counterexample: a = 1, b = 2. Then (1 / 2) / 2 = 1/4, and 1 / (2 / 2) = 1 / 1 = 1.

 example : left_autodistributive_special 1 2 = false := by
   unfold left_autodistributive_special
   have h1 : (1 : ℚ) / 2 = 1 / 2 := rfl
   have h2 : (1 / 2) / 2 = 1 / 4 := by
     simp [Rat.div_def, Rat.mul_def]
   have h3 : (2 : ℚ) * 2 = 4 := by simp [Rat.mul_def]
   have h4 : 1 / (2 * 2 : ℚ) = 1 / 4 := by simp [Rat.mul_def, Rat.inv_def, h3]
   have h5 : ((1:ℚ) / 2) / 2 = 1 / 4 := by simp [Rat.div_def, Rat.mul_def, Rat.inv_def]
   have h6 : ((1:ℚ) / 2) / 2 ≠ 1 / (2 / 2 : ℚ) := by
     have h7 : (1 / 2 : ℚ) / 2 = 1 / 4 := by simp [Rat.div_def, Rat.mul_def, Rat.inv_def]
     have h8 : (2 / 2 : ℚ) = 1 := by simp [Rat.div_def, Rat.mul_def, Rat.inv_def]
     have h9 : 1 / (2 / 2 : ℚ) = 1 := by simp [Rat.div_def, Rat.mul_def, Rat.inv_def, h8]
     exact Rat.ne_of_num_ne_num (by norm_num) (by norm_num)
   exact h6so *does not* hold in general for division.
