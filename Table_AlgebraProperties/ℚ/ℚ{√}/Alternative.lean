import Mathlib.Data.Rat.Basic
import Mathlib.Data.Real.Irrational
import Mathlib.Topology.Instances.Rat

def sqrt (x : ℚ) : ℚ :=
  if x ≥ 0 then (Real.sqrt (Real.ofRat x)).toRat else 0

-- Define the operation * as square root of the product.
def op (a b : ℚ) : ℚ :=
  sqrt (a * b)

-- Check right alternative property: (a * b) * b = a * (b * b)
example : ¬ ∀ a b : ℚ, op (op a b) b = op a (b * b) := by
  push_neg
  use 1, 2
  simp [op, sqrt]

  -- Show that sqrt(sqrt(a*b) * b) ≠ sqrt(a * b*b)
  -- with a = 1 and b = 2, this means sqrt(sqrt(2) * 2) ≠ sqrt(4)

  have h : (Real.sqrt ((Real.sqrt (Real.ofRat (1 * 2))) * Real.sqrt (Real.ofRat 2))).toRat ≠ (Real.sqrt (Real.ofRat (1 * 2 * 2))).toRat := by
    simp
    rw [Real.sqrt_mul_self]
    have : (Real.sqrt 2).toRat ≠ 2 := by
      apply (Real.irrational_sqrt_two.ne_rational).trans_eq (Real.toRat_toReal)
    norm_num
    exact this

  exact h


-- Check left alternative property:  b * (b * a) = (b * b) * a
example : ¬ ∀ a b : ℚ, op b (b * a) = op (b * b) a := by
  push_neg
  use 1, 2
  simp [op, sqrt]

  -- Show that sqrt(b * sqrt(b*a)) ≠ sqrt(a * sqrt(b*b))
  -- with a = 1 and b = 2, this means sqrt(2 * sqrt(2)) ≠ sqrt(4)

  have h : (Real.sqrt ((Real.sqrt (Real.ofRat (2 * 1))) * Real.sqrt (Real.ofRat 2))).toRat ≠ (Real.sqrt (Real.ofRat (1 * 2 * 2))).toRat := by
    simp
    rw [Real.sqrt_mul_self]
    have : (Real.sqrt 2).toRat ≠ 2 := by
      apply (Real.irrational_sqrt_two.ne_rational).trans_eq (Real.toRat_toReal)
    norm_num
    exact this

  exact h
