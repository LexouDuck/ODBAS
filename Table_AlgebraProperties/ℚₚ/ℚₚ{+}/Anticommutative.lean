import Mathlib

open scoped Classical

variable (p : ℕ) [Fact (Nat.Prime p)]

def IsAnticommutative (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ a b : ℚ_[p], op a b = - op b a

theorem addition_is_not_anticommutative : ¬ IsAnticommutative (fun x y => x + y) := by
  intro h
  let a := (1 : ℚ_[p])
  let b := (1 : ℚ_[p])
  have eq1 := h a b -- 1 + 1 = - (1 + 1)
  -- Move terms: 2 * 1 = 0
  have eq2 : (2 : ℚ_[p]) = 0 := by
    rw [← add_eq_neg_iff_eq_add] at eq1
    simp only [add_left_inj, add_neg_eq_zero] at eq1
    exact eq1
  -- But 2 ≠ 0 in ℚ_[p] for p ≠ 2
  have ne2 : (2 : ℚ_[p]) ≠ 0 := by
    norm_cast
    norm_num
  contradiction
