import Mathlib.Data.ZMod.Basic

theorem zmod_add_not_left_autodistrib (p : ℕ) (a b c : ZMod p) :
  ¬(a + (b + c) = (a + b) + (a + c)) ∨ (((2 : ℕ) : ZMod p) = 1) := by
  intro h
  by_cases h2: (((2 : ℕ) : ZMod p) = 1)
  · right
    exact h2
  · left
    intro contra
    have h1 : a + (b + c) = (a + b) + (a + c) := contra
    have h2 : (a + b) + c = (a + b) + (a + c) := by rw [add_assoc a b c]
    have h3 : c = a + c := eq_of_add_eq_add_left (Eq.trans (Eq.symm (add_assoc a b c)) contra)
    have h4 : a = 0

theorem zmod_mul_not_left_autodistrib (p : ℕ) (a b c : ZMod p) :
  ¬(a * (b * c) = (a * b) * (a * c)) ∨ (a=1) ∨ (a=0) := by
  intro h
  
-- In ZMod 2, a * (b * c) = (a * b) * (a * c) iff a = 0 or a = 1,
-- 0 * (b * c) = 0 = 0 * a * c and 1 * (b * c) = 1 * b * 1* c
theorem zmod_2_mul_autodistrib_0 (a : ZMod 2) : (0 : ZMod 2) * (a * a) = (0 : ZMod 2) * a * ((0 : ZMod 2) * a) := by
  simp

-- In ZMod 2, a * (b * c) = (a * b) * (a * c) iff a = 0 or a = 1,
-- 0 * (b * c) = 0 = 0 * a * c and 1 * (b * c) = 1 * b * 1* c
theorem zmod_2_mul_autodistrib_1 (a : ZMod 2) : (1 : ZMod 2) * (a * a) = (1 : ZMod 2) * a * ((1 : ZMod 2) * a) := by
  simp
