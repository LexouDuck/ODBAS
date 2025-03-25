import Mathlib.Data.Rat.Basic
import Mathlib.Data.Real.Irrational
import Mathlib.Topology.Instances.Rat

-- Define the square root operation.
def sqrt (x : ℚ) : ℚ :=
  if x ≥ 0 then (Real.sqrt (Real.ofRat x)).toRat else 0

-- Define the operation * as square root of the product.
def op (a b : ℚ) : ℚ :=
  sqrt (a * b)

-- Check left alternative property: b * (b * a) = (b * b) * a
example : ¬ ∀ a b : ℚ, op b (op b a) = op (b * b) a := by
  push_neg
  use 1, 2
  simp [op, sqrt]

  -- Show that sqrt(b * sqrt(b*a)) ≠ sqrt(sqrt(b*b) * a)
  -- with a = 1 and b = 2, this means sqrt(2 * sqrt(2)) ≠ sqrt(4)

  have h : (Real.sqrt (Real.ofRat (2 * (Real.sqrt (Real.ofRat (2 * 1))).toRat))).toRat ≠ (Real.sqrt (Real.ofRat ((2 * 2) * 1))).toRat := by
    simp
    rw [Real.sqrt_mul_self] -- This simplifies  Real.sqrt(2) * Real.sqrt(2) to 2 (if we had that form)
    have : (Real.sqrt 2).toRat ≠ 2 := by
      apply (Real.irrational_sqrt_two.ne_rational).trans_eq (Real.toRat_toReal)
    norm_num
    exact this

  exact h
