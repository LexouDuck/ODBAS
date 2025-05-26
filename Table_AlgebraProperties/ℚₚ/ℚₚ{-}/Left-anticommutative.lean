import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b c : ℚp p)

 
 def IsLeftAnticommutative (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ a b : ℚp p, op a b = - op a b 


 theorem subtraction_is_not_left_anticommutative : ¬ IsLeftAnticommutative (fun x y => x - y) := by
  unfold IsLeftAnticommutative
  intro h  -- Assume subtraction IS left-anticommutative. We'll derive a contradiction.

  -- Instantiate with specific values: a = 1, b = 0
  let a : ℚp p := 1
  let b : ℚp p := 0

  -- Apply the left-anticommutativity assumption: a - b = - (a - b)
  have h1 : a - b = - (a - b) := h a b

  -- Simplify using our specific values: 1 - 0 = - (1 - 0)
  have h2 : (1 : ℚp p) - (0 : ℚp p) = - ((1 : ℚp p) - (0 : ℚp p)) := by
    unfold a at h1
    unfold b at h1
    exact h1

  -- Simplify further: 1 = -1
  have h3 : (1 : ℚp p) = - (1 : ℚp p) := by
    simp at h2
    exact h2

  -- Add 1 to both sides: 1 + 1 = -1 + 1  => 2 = 0
  have h4 : (2 : ℚp p) = 0 := by
    have h5 : (1 : ℚp p) + (1 : ℚp p) = - (1 : ℚp p) + (1 : ℚp p) := by
      rw [h3]

    simp at h5
    exact h5


  -- 2 ≠ 0 (unless p = 2)
  have h6 : (2 : ℚp p) ≠ 0 := by
    norm_num

  exact False.elim (h6 h4)
