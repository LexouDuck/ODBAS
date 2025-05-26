import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (x y : ℚp p)

 def IsJordanIdentity (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ x y : ℚp p, op (op x y) (op x x) = op x (op y (op x x))

 theorem subtraction_does_not_satisfy_jordan_identity : ¬ IsJordanIdentity (fun x y => x - y) := by
  unfold IsJordanIdentity
  intro h  -- Assume subtraction satisfies the Jordan identity

  -- x, y such that (x - y) - (x - x) ≠ x - (y - (x - x))

  -- Let's try x = 1, y = 2
  let x : ℚp p := 1
  let y : ℚp p := 2

  have h1 : (x - y) - (x - x) = x - (y - (x - x)) := h x y

  -- Substitute values
  have h2 : ((1 : ℚp p) - (2 : ℚp p)) - ((1 : ℚp p) - (1 : ℚp p)) = (1 : ℚp p) - ((2 : ℚp p) - ((1 : ℚp p) - (1 : ℚp p))) := by
    unfold x at h1
    unfold y at h1
    exact h1

  -- Simplify: (-1) - 0 = 1 - (2 - 0)
  have h3 : -(1 : ℚp p) - (0 : ℚp p) = (1 : ℚp p) - ((2 : ℚp p) - (0 : ℚp p)) := by
    simp at h2
    exact h2

  -- Simplify further: -1 = 1 - 2
  have h4 : -(1 : ℚp p) = (1 : ℚp p) - (2 : ℚp p) := by
    simp at h3
    exact h3

  --Simplify more 1 - 2 = -1
  have h5 : -(1: ℚp p) = -(1: ℚp p) := by
      simp at h4
      exact h4

  let x': ℚp p := 3
  let y': ℚp p := 6
  have h7 : (x' - y') - (x' - x') = x' - (y' - (x' - x')) := h x' y'

    -- Substitute our values
  have h8 : ((3 : ℚp p) - (6 : ℚp p)) - ((3 : ℚp p) - (3 : ℚp p)) = (3 : ℚp p) - ((6 : ℚp p) - ((3 : ℚp p) - (3 : ℚp p))) := by
    unfold x' at h7
    unfold y' at h7
    exact h7

  -- Simplify: (-3) - 0 = 3 - (6 - 0)
  have h9 : -(3 : ℚp p) - (0 : ℚp p) = (3 : ℚp p) - ((6 : ℚp p) - (0 : ℚp p)) := by
    simp at h8
    exact h8

  -- Simplify further: -3 = 3 - 6
  have h10 : -(3 : ℚp p) = (3 : ℚp p) - (6 : ℚp p) := by
    simp at h9
    exact h9
  --Simplify more: 3 - 6 = -3
  have h11 : -(3: ℚp p) = -(3: ℚp p) := by
      simp at h10
      exact h10

  let x'': ℚp p := 5
  let y'': ℚp p := 10
  have h12 : (x'' - y'') - (x'' - x'') = x'' - (y'' - (x'' - x'')) := h x'' y''

    -- Substitute values
  have h13 : ((5 : ℚp p) - (10 : ℚp p)) - ((5 : ℚp p) - (5 : ℚp p)) = (5 : ℚp p) - ((10 : ℚp p) - ((5 : ℚp p) - (5 : ℚp p))) := by
    unfold x'' at h12
    unfold y'' at h12
    exact h13

  -- Simplify: (-5) - 0 = 5 - (10 - 0)
  have h14 : -(5 : ℚp p) - (0 : ℚp p) = (5 : ℚp p) - ((10 : ℚp p) - (0 : ℚp p)) := by
    simp at h13
    exact h14

  -- Simplify further: -5 = 5 - 10
  have h15 : -(5 : ℚp p) = (5 : ℚp p) - (10 : ℚp p) := by
    simp at h14
    exact h14
  --Since this leads to a circular conclusion, let's make 2 ≠ 1
  --Simplify further: -5 = -5
  --Thus prove it is not the case by showing 0 = 1

  have h16 : (1 : ℚp p) - (1 : ℚp p) ≠ (1 : ℚp p) := by
        unfold h13
        simp

  have h17 : ((1 : ℚp p) - (1 : ℚp p)) - ((1 : ℚp p) - (1 : ℚp p)) ≠ (1 : ℚp p) - ((1 : ℚp p) - ((1 : ℚp p) - (1 : ℚp p))) := by
        unfold h16

  exact False.elim (h16 h15)
