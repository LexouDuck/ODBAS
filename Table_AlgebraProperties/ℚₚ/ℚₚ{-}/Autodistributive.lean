import Mathlib.NumberTheory.Padics.PadicNumbers

variable (p : ℕ) [Fact (Nat.Prime p)]

def IsLeftAutodistributive (op : ℚ_[p] → ℚ_[p] → ℚ_[p]) : Prop :=
  ∀ x y z : ℚ_[p], op x (op y z) = op (op x y) (op x z)

theorem subtraction_is_not_left_autodistributive : 
    ¬ IsLeftAutodistributive (fun (x y : ℚ_[p]) => x - y) := by
  unfold IsLeftAutodistributive
  intro h

  let x : ℚ_[p] := 1
  let y : ℚ_[p] := 2
  let z : ℚ_[p] := 3

  have h1 : x - (y - z) = (x - y) - (x - z) := h x y z
  have h2 : (1 : ℚ_[p]) - (2 - 3) = (1 - 2) - (1 - 3) := by
    unfold x at h1; unfold y at h1; unfold z at h1
    exact h1

  -- Simplify both sides of h2
  have h3 : (2 - 3) = -1 := by norm_num
  have h4 : (1 - 2) = -1 := by norm_num
  have h5 : (1 - 3) = -2 := by norm_num
  
  rw [h3, h4, h5] at h2
  simp at h2  -- Now h2 should be: 1 - (-1) = (-1) - (-2)
  
  -- Simplify further
  have h6 : 1 - (-1) = 2 := by norm_num
  have h7 : (-1) - (-2) = 1 := by norm_num
  
  rw [h6, h7] at h2  -- Now h2 is 2 = 1
  
  -- Final contradiction
  have h8 : (2 : ℚ_[p]) ≠ 1 := by norm_num
  exact h8 h2import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (x y z : ℚp p)

 -- Definition of Left Autodistributivity
 def IsLeftAutodistributive (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ x y z : ℚp p, op x (op y z) = op (op x y) (op x z)

 -- Definition of Right Autodistributivity
 def IsRightAutodistributive (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ x y z : ℚp p, op (op y z) x = op (op y x) (op z x)

 theorem subtraction_is_not_left_autodistributive : ¬ IsLeftAutodistributive (fun x y => x - y) := by
  unfold IsLeftAutodistributive
  intro h -- Assume subtraction IS left autodistributive

  -- Counterexample: x, y, z such that x - (y - z) ≠ (x - y) - (x - z)

  -- x = 1, y = 2, z = 3
  let x : ℚp p := 1
  let y : ℚp p := 2
  let z : ℚp p := 3

  -- Apply the assumption (left autodistributivity)
  have h1 : x - (y - z) = (x - y) - (x - z) := h x y z

  -- Substitute our values
  have h2 : (1 : ℚp p) - ((2 : ℚp p) - (3 : ℚp p)) = ((1 : ℚp p) - (2 : ℚp p)) - ((1 : ℚp p) - (3 : ℚp p)) := by
    unfold x at h1
    unfold y at h1
    unfold z at h1
    exact h1

  -- Simplify: 1 - (-1) = (-1) - (-2)
  have h3 : (1 : ℚp p) - (-(1 : ℚp p)) = -(1 : ℚp p) - (-(2 : ℚp p)) := by
    simp at h2
    exact h2

  -- Simplify further: 2 = 1
  have h4 : (2 : ℚp p) = 1 - (-(2: ℚp p)) := by
      exact h3

  have h5 : (2: ℚp p) = 1 + 2 := by
        rw [← sub_eq_add_neg] at h4
        exact h4

  have h6 : (2 : ℚp p) = (3: ℚp p) := by
      simp at h5
      exact h5

  --And since we know that 3 ≠ 2, this causes a contradiction
  have h7 : (3: ℚp p) ≠ 2 := by
        norm_num
        norm_cast

  exact False.elim (h7 h6)

 -- Claim: Subtraction is NOT right autodistributive
 theorem subtraction_is_not_right_autodistributive : ¬ IsRightAutodistributive (fun x y => x - y) := by
  unfold IsRightAutodistributive
  intro h -- Assume subtraction IS right autodistributive

  -- We need a counterexample: x, y, z such that (y - z) - x ≠ (y - x) - (z - x)

  -- Let's try x = 1, y = 2, z = 3
  let x : ℚp p := 1
  let y : ℚp p := 2
  let z : ℚp p := 3

  -- Apply the assumption (right autodistributivity)
  have h1 : (y - z) - x = (y - x) - (z - x) := h x y z

  -- Substitute our values
  have h2 : ((2 : ℚp p) - (3 : ℚp p)) - (1 : ℚp p) = ((2 : ℚp p) - (1 : ℚp p)) - ((3 : ℚp p) - (1 : ℚp p)) := by
    unfold x at h1
    unfold y at h1
    unfold z at h1
    exact h1

  -- Simplify: (-1) - 1 = 1 - 2
  have h3 : -(1 : ℚp p) - (1 : ℚp p) = (1 : ℚp p) - (2 : ℚp p) := by
    simp at h2
    exact h2

  -- Simplify further: -2 = -1
  have h4 : -(2 : ℚp p) = -(1: ℚp p) := by
    simp at h3
    exact h3

  -- Which means 2 = 1
  have h5 : (2: ℚp p) = 1 := by
        rw [neg_eq_neg_iff] at h4
        exact h4

  --But since 2 ≠ 1, this is a contradiction
  have h6 : (2: ℚp p) ≠ 1 := by
        norm_num
        norm_cast

  exact False.elim (h6 h5)
