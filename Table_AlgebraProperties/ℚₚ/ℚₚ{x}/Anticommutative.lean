import Mathlib.Data.Qadic.Basic

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

def IsAnticommutative (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ x y : ℚp p, op x y = -(op y x)

theorem multiplication_is_not_anticommutative : ¬ IsAnticommutative (fun x y => x * y) := by
  unfold IsAnticommutative
  intro h -- Assume multiplication IS anticommutative

  -- Find x, y such that x * y ≠ -(y * x)
  -- Because multiplication is commutative, x * y = y * x
  -- Therefore we need x * y to not equal -(x * y)
  -- x * y =/= - (x * y) is same as x * y + x * y =/= 0
  -- 2 * x * y =/= 0, therefore x * y =/= 0
  -- therefore, we must create x such that it does not equal 0 and 1
  -- Let x = 2, y = 3

  let x : ℚp p := 2
  let y : ℚp p := 3

  have h1 : x * y = -(y * x) := h x y

  --Substitute values
  have h2 : (2 : ℚp p) * (3 : ℚp p) = -((3 : ℚp p) * (2 : ℚp p)) := by
    unfold x at h1
    unfold y at h1
    exact h1

  --Simplify
  have h3 : (6 : ℚp p) = -(6 : ℚp p) := by
    simp at h2
    exact h2

  --Therefore, that means 6 = -6
  -- 12 = 0

  -- Show Inequality (6 does not equal negative six)
  have h4 : (6 : ℚp p) ≠ -(6 : ℚp p) := by
    norm_num

  exact h4 h3
