import Mathlib.Data.Rat.Basic


 def op (x y : ℚ) : ℚ := x / y

 example : ¬ ∀ (a b : ℚ), (op (op a b) b) = (op a (op b b)) := by
  intro h
  let a := 4 : ℚ
  let b := 2 : ℚ
  have h1 : (op (op a b) b) = (op a (op b b)) := h a b
  have h2 : (op (op a b) b) = 1 := by norm_num
  have h3 : (op a (op b b)) = 4 := by norm_num
  rw [h2, h3] at h1
  exact qed at h1

 example : ¬ ∀ (a b c : ℚ), (op (op a b) c) = (op a (op b c)) := by
  intro h
  let a := 4 : ℚ
  let b := 2 : ℚ
  let c := 2 : ℚ
  have h1 : (op (op a b) c) = (op a (op b c)) := h a b c
  have h2 : (op (op a b) c) = 1 := by norm_num
  have h3 : (op a (op b c)) = 4 := by norm_num
  rw [h2, h3] at h1
  exact qed at h1
