import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b c : ℚp p)

 def IsRightAnticommutative (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ a b : ℚp p, op a b = - op b b  -- Note that the right value is being used again.

 theorem subtraction_is_not_right_anticommutative : ¬ IsRightAnticommutative (fun x y => x - y) := by
  unfold IsRightAnticommutative
  intro h  -- Assume subtraction IS right-anticommutative. We'll derive a contradiction.

  -- Instantiate with specific values: a = 0, b = 1
  let a : ℚp p := 0
  let b : ℚp p := 1

  -- Apply the right-anticommutativity assumption: a - b = - (b - b)
  have h1 : a - b = - (b - b) := h a b

  -- Simplify using our specific values: 0 - 1 = - (1 - 1)
  have h2 : (0 : ℚp p) - (1 : ℚp p) = - ((1 : ℚp p) - (1 : ℚp p)) := by
    unfold a at h1
    unfold b at h1
    exact h1

  -- Simplify further: -1 = 0
  have h3 : -(1 : ℚp p) = 0 := by
    simp at h2
    exact h2

  -- Therefore, -1 = 0 which is equivalent to 1 = 0
  have h4: (1 : ℚp p) = 0 := by
        rw [← neg_neg (1 : ℚp p)]
        rw [neg_eq_zero]
        exact h3

  -- We know that 1 ≠ 0
  have h5 : (1 : ℚp p) ≠ 0 := by
    norm_num

  exact False.elim (h5 h4)
