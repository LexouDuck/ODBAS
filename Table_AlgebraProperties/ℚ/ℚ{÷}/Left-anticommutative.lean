import Mathlib.Data.Rat.Basic


 def div (a b : ℚ) : ℚ := a / b


 example (a b : ℚ) : (div (div a b) b) = div a (div b b) := by
   simp [div]
   have h : b ≠ 0 := by
     cases b with
     | mk num den h1 =>
       rw[Rat.mk_eq_zero] at h1
       intro h1_contra
       apply (Rational.denom_pos b).elim
       simp [h1_contra] at h1
       exfalso
       exact h1 h1_contra
   field_simp
   rw[div_mul_eq_div_div]
   rw[div_self h]

 example (a b c : ℚ) : (div (div a b) c) = div a (div b c) := by
   simp [div]


 -- Assuming (a / b) / c = a / (b / c)
 -- Let a = 1, b = 2, c = 3
 -- (1 / 2) / 3 = 1 / 6
 -- 1 / (2 / 3) = 3 / 2
 -- 1 / 6 ≠ 3 / 2, so (a / b) / c ≠ a / (b / c)

 -- Proof by contradiction
 example (a b c : ℚ) : ¬ ((div (div a b) c) = div a (div b c)) := by
   intro h
   let a : ℚ := 1
   let b : ℚ := 2
   let c : ℚ := 3
   have h1 : div (div a b) c = div (div 1 2) 3 := by rfl
   have h2 : div a (div b c) = div 1 (div 2 3) := by rfl

   simp[div] at h1 h2
   simp[Rat.div_def] at h1 h2

   have h3 : ((1 : ℚ) * (2⁻¹ : ℚ)) * (3⁻¹ : ℚ) = (1 : ℚ) / 6 := by
     field_simp
     norm_num

   have h4 : (1 : ℚ) * ((2 : ℚ) * (3⁻¹ : ℚ))⁻¹ = (3 : ℚ) / 2 := by
     field_simp
     norm_num

   have h5 : (1 : ℚ) / 6 ≠ (3 : ℚ) / 2 := by
      simp
      norm_num

   rw [h1, h2] at h
   rw [h3, h4] at h
