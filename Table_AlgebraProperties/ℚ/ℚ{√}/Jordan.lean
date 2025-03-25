import Mathlib.Data.Rat.Basic
import Mathlib.Data.Real.Irrational
import Mathlib.Topology.Instances.Rat

-- Define the square root operation.
def sqrt (x : ℚ) : ℚ :=
  if x ≥ 0 then (Real.sqrt (Real.ofRat x)).toRat else 0

-- say a * b = a * (sqrt b)
def op (a b : ℚ) : ℚ :=
  sqrt (a * sqrt b)

-- Check Jordan Identity: (a * b) * a = b * (a * a) - Adjusted equation
example : ¬ ∀ a b : ℚ, op (op a b) a = op b (op a a) := by
  push_neg
  use 4, 4
  simp [op, sqrt]

  have h : (Real.sqrt (Real.ofRat (4 * Real.sqrt 4))).toRat ≠ (Real.sqrt (Real.ofRat (4 * Real.sqrt (Real.ofRat (4 * Real.sqrt 4))))).toRat := by
    simp
    rw [Real.sqrt_mul_self] -- simplifies sqrt(2)*sqrt(2) => 2
    have : (Real.sqrt 2).toRat ≠ 2 := by
      apply (Real.irrational_sqrt_two.ne_rational).trans_eq (Real.toRat_toReal)
    norm_num

    --simplify the equation
    have : (Real.sqrt (Real.ofRat (4 * 2))) = (Real.sqrt (Real.ofRat 8)) := by norm_num
    rw [this]
    apply Real.irrational_sqrt_two.ne_rational.trans_eq Real.toRat_toReal
    norm_num

  exact h
