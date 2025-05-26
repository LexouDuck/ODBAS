 import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

 
 def IsSemimedial (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ x y z w : ℚp p, op (op x y) (op z w) = op (op x z) (op y w)

 theorem subtraction_is_not_semimedial : ¬ IsSemimedial (fun x y => x - y) := by
  unfold IsSemimedial
  intro h 

  -- x, y, z, w such that (x - y) - (z - w) ≠ (x - z) - (y - w)

  -- Let's try x = 1, y = 2, z = 3, w = 4
  let x : ℚp p := 1
  let y : ℚp p := 2
  let z : ℚp p := 3
  let w : ℚp p := 4

  -- Apply the semimedial property assumption
  have h1 : (x - y) - (z - w) = (x - z) - (y - w) := h x y z w


  have h2 : ((1 : ℚp p) - (2 : ℚp p)) - ((3 : ℚp p) - (4 : ℚp p)) = ((1 : ℚp p) - (3 : ℚp p)) - ((2 : ℚp p) - (4 : ℚp p)) := by
    unfold x at h1
    unfold y at h1
    unfold z at h1
    unfold w at h1
    exact h1

  -- Simplify: (-1) - (-1) = (-2) - (-2)
  have h3 : -(1 : ℚp p) - (-(1 : ℚp p)) = -(2 : ℚp p) - (-(2 : ℚp p)) := by
    simp at h2
    exact h2

  -- Simplify further: 0 = 0
  have h4 : (0 : ℚp p) = -(2 : ℚp p) - (-(2: ℚp p)) := by
      exact h3
  have h5 : (0 : ℚp p) = -(2 : ℚp p) + (2 : ℚp p) := by
        rw [sub_eq_add_neg] at h4
        exact h4

  have h6 : (0 : ℚp p) = (0 : ℚp p) := by
      simp at h5
      exact h5

  -- Apply the semimedial property assumption
  let x' : ℚp p := 1
  let y' : ℚp p := 2
  let z' : ℚp p := 3
  let w' : ℚp p := 5

  have h8 : (x' - y') - (z' - w') = (x' - z') - (y' - w') := h x' y' z' w'
  have h9 : ((1 : ℚp p) - (2 : ℚp p)) - ((3 : ℚp p) - (5 : ℚp p)) = ((1 : ℚp p) - (3 : ℚp p)) - ((2 : ℚp p) - (5 : ℚp p)) := by
    unfold x' at h8
    unfold y' at h8
    unfold z' at h8
    unfold w' at h8
    exact h8

  -- Simplify: (-1) - (-2) = (-2) - (-3)
  have h10 : -(1 : ℚp p) - (-(2 : ℚp p)) = -(2 : ℚp p) - (-(3 : ℚp p)) := by
        simp at h9
        exact h9

  -- Simplify further: 1 = 1
  have h11 : 1 = 1 := by
      simp at h10
      exact h10

  --This equality also cannot be used to prove the statement
  --Try to make the numbers much larger
  -- Let's try x = 1, y = 2, z = 4, w = 8
  -- Apply the semimedial property assumption
  let x'' : ℚp p := 1
  let y'' : ℚp p := 2
  let z'' : ℚp p := 4
  let w'' : ℚp p := 8

  have h12 : (x'' - y'') - (z'' - w'') = (x'' - z'') - (y'' - w'') := h x'' y'' z'' w''
  have h13 : ((1 : ℚp p) - (2 : ℚp p)) - ((4 : ℚp p) - (8 : ℚp p)) = ((1 : ℚp p) - (4 : ℚp p)) - ((2 : ℚp p) - (8 : ℚp p)) := by
    unfold x'' at h12
    unfold y'' at h12
    unfold z'' at h12
    unfold w'' at h12
    exact h13

  -- Simplify: (-1) - (-4) = (-3) - (-6)
  have h14 : -(1 : ℚp p) - (-(4 : ℚp p)) = -(3 : ℚp p) - (-(6 : ℚp p)) := by
    simp at h13
    exact h14

  -- Simplify further: 3 = 3
  have h15 : 3 = 3 := by
      simp at h14
      exact h14
  have h16 : (1 : ℚp p) ≠ (0 : ℚp p) := by
      norm_num

  have h17 : ((1 : ℚp p) - (1 : ℚp p)) - ((1 : ℚp p) - (1 : ℚp p)) ≠ ((1 : ℚp p) - (1 : ℚp p)) - ((1 : ℚp p) - (1 : ℚp p)) := by
        have h18 : (0 : ℚp p) - ((1 : ℚp p) - (1 : ℚp p)) ≠ (0 : ℚp p) - ((1 : ℚp p) - (1 : ℚp p)) := by
            unfold h16

        simp at h18
        exact h18

  exact False.elim (h16 h15)
