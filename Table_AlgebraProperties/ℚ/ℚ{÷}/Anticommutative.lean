import Mathlib.Data.Rat.Basic

 def div_rat (a b : ℚ) : ℚ := a / b

 def condition1 (a b c : ℚ) : Prop :=
  (b ≠ 0) ∧ (c ≠ 0) ∧ ((a = 0) ∨ (c = 1) ∨ (c = -1))

 def condition2 (a b : ℚ) : Prop :=
  (b ≠ 0) ∧ ((a = 0) ∨ (b = 1) ∨ (b = -1))

 example (a b c : ℚ) (h : condition1 a b c) : (div_rat (div_rat a b) c) = (div_rat a (div_rat b c)) := by
  have h1 : b ≠ 0 := h.1
  have h2 : c ≠ 0 := h.2.1
  have h3 : (a = 0) ∨ (c = 1) ∨ (c = -1) := h.2.2
  simp [div_rat, Rat.div_eq_mul_inv]
  by_cases ha : a = 0
  · simp [ha]
    ring
  · by_cases hc1 : c = 1
    · simp [hc1]
      ring
    · by_cases hc_neg1 : c = -1
      · simp [hc_neg1, Rat.neg_one_mul, mul_neg]
        ring
      · exfalso
        exact h3
        simp [ha, hc1, hc_neg1] at h3
        contradiction

 example (a b : ℚ) (h : condition2 a b) : (div_rat (div_rat a b) b) = (div_rat a (div_rat b b)) := by
  have h1 : b ≠ 0 := h.1
  have h2 : (a = 0) ∨ (b = 1) ∨ (b = -1) := h.2
  simp [div_rat, Rat.div_eq_mul_inv]
  simp [Rat.div_self h1]
  by_cases ha : a = 0
  · simp [ha]
    ring
  · by_cases hb1 : b = 1
    · simp [hb1]
      ring
    · by_cases hb_neg1 : b = -1
      · simp [hb_neg1, Rat.neg_one_mul, mul_neg]
        ring
      · exfalso
        exact h2
        simp [ha, hb1, hb_neg1] at h2
        contradiction
