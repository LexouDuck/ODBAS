import Mathlib.Data.Complex.Basic

 variable (a b c : ℂ)

 def IsAnticommutative (op : ℂ → ℂ → ℂ) : Prop :=
  ∀ a b : ℂ, op a b = - op b a

 theorem addition_is_not_anticommutative : ¬ IsAnticommutative (fun x y => x + y) := by
  unfold IsAnticommutative
  intro h
  let a := 1
  let b := 1
  have h1 : a + b = - (b + a) := h a b
  have h2 : (1 : ℂ) + 1 = - ((1 : ℂ) + 1) := by
    unfold a at h1
    unfold b at h1
    exact h1
  simp at h2
  have h3 : (2 : ℂ) = - (2 : ℂ) := h2
  have h4 : (2 : ℂ) + (2 : ℂ) = 0 := by
    rw [h3]
    simp
  have h5 : (4 : ℂ) = 0 := h4
  have h6 : (4 : ℂ) ≠ 0 := by norm_num
  exact False.elim (h6 h5)
