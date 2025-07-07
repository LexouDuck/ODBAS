import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic

variable (p : ℕ) [Fact (Nat.Prime p)] (x y : ℚ_[p])

/-- Definition of Left Alternativity -/
def IsLeftAlternative {α : Type} (op : α → α → α) : Prop :=
  ∀ x y : α, op (op x x) y = op x (op x y)

/-- Definition of Right Alternativity -/
def IsRightAlternative {α : Type} (op : α → α → α) : Prop :=
  ∀ x y : α, op (op x y) y = op x (op y y)

theorem subtraction_is_not_left_alternative : 
    ¬ IsLeftAlternative (fun (x y : ℚ_[p]) => x - y) := by
  intro h
  have h1 := h 1 2
  -- Simplify (1 - 1) - 2 = 1 - (1 - 2)
  simp only [sub_self, sub_sub] at h1  -- 0 - 2 = 1 - (-1)
  simp only [zero_sub, sub_neg_eq_add] at h1  -- -2 = 2
  norm_num at h1  -- Contradiction: -2 ≠ 2

theorem subtraction_is_not_right_alternative : 
    ¬ IsRightAlternative (fun (x y : ℚ_[p]) => x - y) := by
  intro h
  have h1 := h 1 2
  -- Simplify (1 - 2) - 2 = 1 - (2 - 2)
  simp only [sub_self, sub_sub] at h1  -- (-1) - 2 = 1 - 0
  simp only [sub_zero, ← sub_add] at h1  -- -3 = 1
  norm_num at h1  -- Contradiction: -3 ≠ 1
