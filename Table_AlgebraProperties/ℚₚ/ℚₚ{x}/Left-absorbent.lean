import Mathlib.Data.Qadic.Basic

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

-- Property: a is left-absorbent for op
def IsLeftAbsorbent (op : ℚp p → ℚp p → ℚp p) (a : ℚp p) : Prop :=
  ∀ x : ℚp p, op a x = a

theorem zero_is_left_absorbent_for_multiplication : IsLeftAbsorbent (fun x y => x * y) 0 := by
  unfold IsLeftAbsorbent
  intro x
  show (0 : ℚp p) * x = 0
  ring

theorem one_is_not_left_absorbent_for_multiplication : ¬ IsLeftAbsorbent (fun x y => x * y) 1 := by
  unfold IsLeftAbsorbent
  intro h -- Assume 1 IS left-absorbent for multiplication.

  -- Find a case where 1 * x ≠ 1
  let x : ℚp p := 2

  -- Apply the left absorbent assumption
  have h1 : (fun x y => x * y) 1 x = 1 := h x

  -- Substitute values
  have h2 : (1 : ℚp p) * (2 : ℚp p) = 1 := by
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
