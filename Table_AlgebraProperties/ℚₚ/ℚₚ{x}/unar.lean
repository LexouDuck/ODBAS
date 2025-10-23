import Mathlib.Data.Qadic.Basic

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

def Unar (f : ℚp p → ℚp p) : Prop :=
  ∀ x : ℚp p, f x = 1

-- Function: x^2 + 1
def quadratic_plus_one (x : ℚp p) : ℚp p := x * x + 1

theorem quadratic_plus_one_is_not_always_one : ¬ IsAlwaysOne (quadratic_plus_one p) := by
  unfold IsAlwaysOne
  intro h  -- Assume quadratic_plus_one *is* always 1
  -- This will lead to a contradiction.

  let x : ℚp p := 2

  -- Apply assumption
  have h1 : (quadratic_plus_one p) x = 1 := h x
  have h2 : (quadratic_plus_one p) (2 : ℚp p) = 1 := by
    unfold x at h1
    exact h1

  -- Simplify
  have h3 : (2 : ℚp p) * (2 : ℚp p) + 1 = 1 := by
    rw [quadratic_plus_one] at h2
    exact h2
  have h4 : 4 + 1 = 1 := by
    simp at h3
    exact h3
  have h5 : 5 = 1 := by
    simp at h4
    exact h4

  -- Show the inequality
  have h6 : (5 : ℚp p) ≠ 1 := by
    norm_num

  -- Contradiction
  exact h6 h5
