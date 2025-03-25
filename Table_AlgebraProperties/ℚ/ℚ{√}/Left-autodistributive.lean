import Mathlib.Data.Rat.Basic
import Mathlib.Data.Real.Irrational
import Mathlib.Topology.Instances.Rat

def sqrt (x : ℚ) : ℚ :=
  if x ≥ 0 then (Real.sqrt (Real.ofRat x)).toRat else 0

def op (a b : ℚ) : ℚ :=
  sqrt a

-- Check left autodistributivity: (a * b) * b = a * (b * b)
example : ¬ ∀ a b : ℚ, op (op a b) b = op a (op b b) := by
  push_neg
  use 4, -1
  simp [op, sqrt]
  have h1 : Real.sqrt (Real.ofRat 2) ≠ 2 := by
    exact Real.irrational_sqrt_two.ne_rational
  have h2 : (Real.sqrt (Real.ofRat 2)).toRat ≠ 2 := by
    intro h
    have h3 : Real.sqrt (Real.ofRat 2) = 2 := by
      apply Real.toRat_eq_iff_eq.mp h
    contradiction
    assumption
  exact h2
example : ¬ ∀ a b c : ℚ, op (op a b) c = op a (op b c) := by
  push_neg
  use 4, 1, -1
  simp [op, sqrt]
  have h1 : Real.sqrt (Real.ofRat 2) ≠ 2 := by
    exact Real.irrational_sqrt_two.ne_rational
  have h2 : (Real.sqrt (Real.ofRat 2)).toRat ≠ 2 := by
    intro h
    have h3 : Real.sqrt (Real.ofRat 2) = 2 := by
      apply Real.toRat_eq_iff_eq.mp h
    contradiction
    assumption
  exact h2
