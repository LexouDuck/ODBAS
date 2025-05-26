import Mathlib.Data.Qadic.Basic

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

def IsLeftAutodistributive (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ x y z : ℚp p, op x (op y z) = op (op x y) (op x z)

def IsRightAutodistributive (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ x y z : ℚp p, op (op x y) z = op (op x z) (op y z)


theorem multiplication_is_not_left_autodistributive : ¬ IsLeftAutodistributive (fun x y => x * y) := by
  unfold IsLeftAutodistributive
  intro h
  -- Assume multiplication *is* left autodistributive.
  -- We want to find x, y, z such that x * (y * z) ≠ (x * y) * (x * z)

  -- Let's try x = 2, y = 3, z = 4
  let x : ℚp p := 2
  let y : ℚp p := 3
  let z : ℚp p := 4

  --Apply autodistributive assumption
  have h1 : x * (y * z) = (x * y) * (x * z) := h x y z

  --Substitute Values
  have h2 : (2 : ℚp p) * ((3 : ℚp p) * (4 : ℚp p)) = ((2 : ℚp p) * (3 : ℚp p)) * ((2 : ℚp p) * (4 : ℚp p)) := by
    unfold x at h1
    unfold y at h1
    unfold z at h1
    exact h1

  --Simplify
  have h3 : (2 : ℚp p) * (12 : ℚp p) = (6 : ℚp p) * (8 : ℚp p) := by
    simp at h2
    exact h2

  --Simplify further
  have h4 : (24 : ℚp p) = (48 : ℚp p) := by
    simp at h3
    exact h3

  --Show they are not equal
  have h5 : (24 : ℚp p) ≠ (48 : ℚp p) := by
    norm_num

  --Contradiction
  exact h5 h4

theorem multiplication_is_not_right_autodistributive : ¬ IsRightAutodistributive (fun x y => x * y) := by
  unfold IsRightAutodistributive
  intro h
  -- Assume multiplication *is* right autodistributive.
  -- We want to find x, y, z such that (x * y) * z ≠ (x * z) * (y * z)

  -- Let's try x = 2, y = 3, z = 4
  let x : ℚp p := 2
  let y : ℚp p := 3
  let z : ℚp p := 4

  --Apply autodistributive assumption
  have h1 : (x * y) * z = (x * z) * (y * z) := h x y z

  --Substitute Values
  have h2 : ((2 : ℚp p) * (3 : ℚp p)) * (4 : ℚp p) = ((2 : ℚp p) * (4 : ℚp p)) * ((3 : ℚp p) * (4 : ℚp p)) := by
    unfold x at h1
    unfold y at h1
    unfold z at h1
    exact h1

  --Simplify
  have h3 : (6 : ℚp p) * (4 : ℚp p) = (8 : ℚp p) * (12 : ℚp p) := by
    simp at h2
    exact h2

  --Simplify further
  have h4 : (24 : ℚp p) = (96 : ℚp p) := by
    simp at h3
    exact h3

  --Show they are not equal
  have h5 : (24 : ℚp p) ≠ (96 : ℚp p) := by
    norm_num

  --Contradiction
  exact h5 h4
