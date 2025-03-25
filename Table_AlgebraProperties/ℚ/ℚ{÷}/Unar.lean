import Mathlib.Data.Rat.Basic

 def div_op (a b : ℚ) : ℚ := a / b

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
    have left_side : (a / b) / c = 1 := by
      simp [Rat.div_eq_mul_inv]
      norm_num
    have right_side : a / (b / c) = 4 := by
      simp [Rat.div_eq_mul_inv]
      norm_num
    have neq : (a / b) / c ≠ a / (b / c) := by
      simp [Rat.div_eq_mul_inv]
      norm_num

    exact neq
