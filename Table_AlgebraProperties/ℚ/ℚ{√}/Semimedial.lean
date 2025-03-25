import Mathlib.Data.Rat.Basic
import Mathlib.Data.Real.Irrational
import Mathlib.Topology.Instances.Rat

def sqrt (x : ℚ) : ℚ :=
  if x ≥ 0 then (Real.sqrt (Real.ofRat x)).toRat else 0

def op (a b : ℚ) : ℚ :=
  sqrt (a * b)

-- Right Semimedial Property (interpreted as Right Alternative): (a * b) * b = a * (b * b)
example : ¬ ∀ a b : ℚ, op (op a b) b = op a (b * b) := by
  push_neg
  use 1, 2
  simp [op, sqrt]

  -- We want to show that sqrt(sqrt(a*b) * b) ≠ sqrt(a * b*b)
  -- with a = 1 and b = 2, this means sqrt(sqrt(2) * 2) ≠ sqrt(4)

  have h : (Real.sqrt (Real.ofRat (sqrt (1*2) * sqrt(2)))).toRat ≠ (Real.sqrt (Real.ofRat (1 * 2 * 2))).toRat := by
    simp
    rw [Real.sqrt_mul_self] -- This simplifies  Real.sqrt(2) * Real.sqrt(2) to 2 (if we had that form)
    have : (Real.sqrt 2).toRat ≠ 2 := by
      apply (Real.irrational_sqrt_two.ne_rational).trans_eq (Real.toRat_toReal)
    norm_num
    exact this

  exact h
