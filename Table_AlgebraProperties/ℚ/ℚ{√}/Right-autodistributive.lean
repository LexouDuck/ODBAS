import Mathlib.Data.Rat.Basic
import Mathlib.Data.Real.Irrational
import Mathlib.Topology.Instances.Rat

def sqrt (x : ℚ) : ℚ :=
  if x ≥ 0 then (Real.sqrt (Real.ofRat x)).toRat else 0

def op (a b : ℚ) : ℚ :=
  sqrt b

-- Check right autodistributivity: (a * b) * b = a * (op b b)
example : ¬ ∀ a b : ℚ, op (op a b) b = op a (op b b) := by
  push_neg
  use 0, 4
  simp [op, sqrt]

  have h1 : (Real.sqrt (Real.ofRat 4)).toRat = 2 := by
    norm_num

  have h2 : (Real.sqrt (Real.sqrt (Real.ofRat 4))).toRat ≠ 2 := by
    have : Real.sqrt (Real.sqrt (Real.ofRat 4)) = Real.sqrt 2 := by norm_num
    rw [this]
    exact Real.irrational_sqrt_two.ne_rational.trans_eq Real.toRat_toReal

  exact h2

example : ¬ ∀ a b c : ℚ, op (op a b) c = op a (op b c) := by
  push_neg
  use 0, 0, 4
  simp [op, sqrt]

  have h1 : (Real.sqrt (Real.ofRat 4)).toRat = 2 := by
    norm_num

  have h2 : (Real.sqrt (Real.sqrt (Real.ofRat 4))).toRat ≠ 2 := by
    have : Real.sqrt (Real.sqrt (Real.ofRat 4)) = Real.sqrt 2 := by norm_num
    rw [this]
    exact Real.irrational_sqrt_two.ne_rational.trans_eq Real.toRat_toReal

  exact h2
