import Mathlib

variable (p : ℕ) [Fact (Nat.Prime p)]

def IsAnticommutative (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ a b : ℚ_[p], op a b = - op b a

theorem addition_is_not_anticommutative : ¬ IsAnticommutative (fun x y => x + y) := by
  unfold IsAnticommutative
  intro h
  let a := 1
  let b := 1
  have h1 : a + b = - (b + a) := h a b
  have h2 : (1:ℚ_[p]) + 1 = - ((1:ℚ_[p]) + 1) := by
    unfold a at h1
    unfold b at h1
    exact h1
  simp at h2 --So we have 2 = -2 which means 2 + 2 = 0
  have h3: (2 : ℚ_[p]) = - (2 : ℚ_[p]) := h2
  have h4 : (2 : ℚ_[p]) + (2 : ℚ_[p]) = 0 := by
    rw [h3]
    simp
  have h5 : (4: ℚ_[p]) = 0 := by
    norm_cast at h4
    norm_num at h4
    exact h4
  have h6 : (4 : ℚ_[p]) ≠ 0 := by
    norm_cast
    norm_num
