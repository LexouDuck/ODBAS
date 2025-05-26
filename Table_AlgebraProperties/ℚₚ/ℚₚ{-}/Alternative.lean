import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (x y : ℚp p)

 -- Definition of Left Alternativity
 def IsLeftAlternative (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ x y : ℚp p, op (op x x) y = op x (op x y)

 -- Definition of Right Alternativity
 def IsRightAlternative (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ x y : ℚp p, op (op x y) y = op x (op y y)

 theorem subtraction_is_not_left_alternative : ¬ IsLeftAlternative (fun x y => x - y) := by
  unfold IsLeftAlternative
  intro h -- Assume subtraction IS left alternative

  -- x, y such that (x - x) - y ≠ x - (x - y)

  -- Let's try x = 1, y = 2
  let x : ℚp p := 1
  let y : ℚp p := 2


  have h1 : (x - x) - y = x - (x - y) := h x y

  
  have h2 : ((1 : ℚp p) - (1 : ℚp p)) - (2 : ℚp p) = (1 : ℚp p) - ((1 : ℚp p) - (2 : ℚp p)) := by
    unfold x at h1
    unfold y at h1
    exact h1

  -- Simplify: 0 - 2 = 1 - (-1)
  have h3 : (0 : ℚp p) - (2 : ℚp p) = (1 : ℚp p) - (-(1 : ℚp p)) := by
    simp at h2
    exact h2

  -- Simplify further: -2 = 2
  have h4 : -(2 : ℚp p) = (1 : ℚp p) - (-(1 : ℚp p)) := by
        exact h3
  have h5 : -(2: ℚp p) = 1 + 1 := by
      rw [sub_eq_add_neg] at h4
      exact h4
  have h6 : -(2 : ℚp p) = (2 : ℚp p) := by
      simp at h5
      exact h5


  --So 2 = -2 but 2 ≠ -2, thus it is a counter example
  have h7 : (2: ℚp p) ≠ -2 := by
        norm_num

  exact False.elim (h7 h6)

 theorem subtraction_is_not_right_alternative : ¬ IsRightAlternative (fun x y => x - y) := by
  unfold IsRightAlternative
  intro h -- Assume subtraction IS right alternative

  -- Find a counterexample: x, y such that (x - y) - y ≠ x - (y - y)

  -- Let's try x = 1, y = 2
  let x : ℚp p := 1
  let y : ℚp p := 2

  -- Apply the assumption (right alternativity)
  have h1 : (x - y) - y = x - (y - y) := h x y

  -- Substitute our values
  have h2 : ((1 : ℚp p) - (2 : ℚp p)) - (2 : ℚp p) = (1 : ℚp p) - ((2 : ℚp p) - (2 : ℚp p)) := by
    unfold x at h1
    unfold y at h1
    exact h1

  -- Simplify: (-1) - 2 = 1 - 0
  have h3 : -(1 : ℚp p) - (2 : ℚp p) = (1 : ℚp p) - (0 : ℚp p) := by
    simp at h2
    exact h2

  -- Simplify further: -3 = 1
  have h4 : -(3 : ℚp p) = 1 := by
    simp at h3
    exact h3

  --So -3 = 1, but we know that 3 ≠ -1. Therefore it doesn't work
  have h5 : (3: ℚp p) ≠ -(1: ℚp p) := by
        norm_num

  exact False.elim (h5 h4)
