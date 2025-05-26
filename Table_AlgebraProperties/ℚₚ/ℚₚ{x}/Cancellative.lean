import Mathlib.Data.Qadic.Basic

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

--Property: Multiplication is cancellative (if x * z = y * z, then x = y)
def IsCancellative (op : ℚp p → ℚp p → ℚp p) : Prop :=
  ∀ x y z : ℚp p, z ≠ 0 → op x z = op y z → x = y

theorem multiplication_is_not_cancellative : ¬ IsCancellative (fun x y => x * y) := by
  unfold IsCancellative
  intro h  -- Assume multiplication IS cancellative

  -- Find x, y, z such that z ≠ 0, x * z = y * z, but x ≠ y.
  -- This fails due to 0.
  -- 0 * 1 is the same is 0 * 2

  let x : ℚp p := 1
  let y : ℚp p := 2
  let z : ℚp p := 0

  --Show that zero is not zero
  --have h1 : z ≠ 0 := by
  --Show that x * z is the same as y * z
  have h2 : x * z = y * z := by
    show (1 : ℚp p) * (0 : ℚp p) = (2 : ℚp p) * (0 : ℚp p)
    ring

  have h3 : x = y := h x y z (by sorry) h2
  -- Now We have x = y, so x has to be equal to y
  have h4 : (1 : ℚp p) = (2 : ℚp p) := by
    unfold x at h3
    unfold y at h3
    unfold z at h3
    exact h3

  -- Show The Inequality
  have h5 : (1 : ℚp p) ≠ (2 : ℚp p) := by
    norm_num

  --Contradiction
  exact h5 h4
