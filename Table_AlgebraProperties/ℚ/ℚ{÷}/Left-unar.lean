import Mathlib.Data.Rat.Basic

 def div_op (a b : ℚ) : ℚ := a / b

 -- Check if (a / b) / b = a / (b / b) holds
 example : ∀ (a b : ℚ), b ≠ 0 → (a / b) / b = a / (b / b) := by
   intro a b hb -- Assume a and b are rationals, and b ≠ 0
   rw [div_op]
   rw [div_op]
   rw [div_op]
   rw [Rat.div_eq_mul_inv] -- Rewrite division as multiplication by the inverse
   rw [Rat.div_eq_mul_inv]
   rw [Rat.div_eq_mul_inv]
   rw [Rat.mul_assoc]
   rw [Rat.mul_assoc]
   rw [Rat.mul_inv_self hb] -- b * b⁻¹ = 1
   simp


 example : ¬ ∀ (a b c : ℚ), b ≠ 0 → c ≠ 0 → (a / b) / c = a / (b / c) := by
  push_neg -- Move the negation inside the quantifier
  use 8, 2, 2 -- Provide specific values for a, b, and c
  constructor -- Prove both parts of the implication
  · intro h  -- Assume b and c are non-zero (this is needed for division to be defined)
    have hb : 2 ≠ 0 := by norm_num
    have hc : 2 ≠ 0 := by norm_num
    exact ⟨hb, hc⟩
  · intro h -- Assume b and c are non-zero (this is needed for division to be defined)
    let a := (8 : ℚ)
    let b := (2 : ℚ)
    let c := (2 : ℚ)
    have left_side : (a / b) / c = 2 := by
      simp [Rat.div_eq_mul_inv]
      norm_num
    have right_side : a / (b / c) = 8 := by
      simp [Rat.div_eq_mul_inv]
      norm_num
    have neq : (a / b) / c ≠ a / (b / c) := by
      simp [Rat.div_eq_mul_inv]
      norm_num

    exact neq
