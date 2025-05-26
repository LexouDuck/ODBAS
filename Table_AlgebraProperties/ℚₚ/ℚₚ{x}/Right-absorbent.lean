import Mathlib.Data.Qadic.Basic

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

-- Property: a is right-absorbent for op
def IsRightAbsorbent (op : ℚp p → ℚp p → ℚp p) (a : ℚp p) : Prop :=
  ∀ x : ℚp p, op x a = a

theorem zero_is_right_absorbent_for_multiplication : IsRightAbsorbent (fun x y => x * y) 0 := by
  unfold IsRightAbsorbent
  intro x
  show x * (0 : ℚp p) = 0
  ring

theorem one_is_not_right_absorbent_for_multiplication : ¬ IsRightAbsorbent (fun x y => x * y) 1 := by
  unfold IsRightAbsorbent
  intro h -- Assume 1 IS right-absorbent for multiplication.

  -- Find a case where x * 1 ≠ 1
  let x : ℚp p := 2

  -- Apply the right absorbent assumption
  have h1 : (fun x y => x * y) x 1 = 1 := h x

  -- Substitute values
  have h2 : (2 : ℚp p) * (1 : ℚp p) = 1 := by
    unfold x at h1
    exact h1

  -- Simplify
  have h3 : (2 : ℚp p) = 1 := by
    simp at h2
    exact h2

  -- Show inequality
  have h4 : (2 : ℚp p) ≠ 1 := by
    norm_num

  -- Contradiction
  exact h4 h3
