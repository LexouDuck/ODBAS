import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (x y : ℚp p)

 def IsFlexible (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ x y : ℚp p, op (op x y) x = op x (op y x)
 theorem subtraction_is_not_flexible : ¬ IsFlexible (fun x y => x - y) := by
  unfold IsFlexible
  intro h -- Assume subtraction IS flexible

  -- (x - y) - x ≠ x - (y - x)

  -- Choose simple values: x = 1, y = 2
  let x : ℚp p := 1
  let y : ℚp p := 2

  -- Apply the flexible property assumption
  have h1 : (x - y) - x = x - (y - x) := h x y

  -- Substitute our values
  have h2 : ((1 : ℚp p) - (2 : ℚp p)) - (1 : ℚp p) = (1 : ℚp p) - ((2 : ℚp p) - (1 : ℚp p)) := by
    unfold x at h1
    unfold y at h1
    exact h1

  -- Simplify: (-1) - 1 = 1 - 1
  have h3 : (-(1 : ℚp p)) - (1 : ℚp p) = (1 : ℚp p) - (1 : ℚp p) := by
    simp at h2
    exact h2

  -- Simplify further: -2 = 0
  have h4 : -(2 : ℚp p) = 0 := by
    simp at h3
    exact h3

  -- Therefore, -2 = 0 (or equivalently, 2 = 0), which is a contradiction
  --We can use this to help show the negation is not true

  have h5 : (2 : ℚp p) ≠ 0 := by
      norm_num
  have h6 : (2 : ℚp p) = 0 := by
        rw [← neg_neg (2 : ℚp p)]
        rw [neg_eq_zero]
        exact h4
