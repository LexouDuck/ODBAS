import Mathlib.Data.Real.Basic
import Mathlib.Tactic

def unar_associativity (a b c : ℝ) : Prop :=
  a - (b - c) = a - b

def unar_commutativity (a b c : ℝ) : Prop :=
  (a - b) - c = (b - a) - c

theorem not_unar_associativity : ¬ ∀ (a b c : ℝ), unar_associativity a b c := by
  push_neg -- Negate the universal quantifier
  use 1, 2, 3
  unfold unar_associativity 
  norm_num 
  exact mt Eq.refl (show 2 ≠ -1 by norm_num)
  

theorem not_unar_commutativity : ¬ ∀ (a b c : ℝ), unar_commutativity a b c := by
  push_neg 
  use 1, 2, 3
  unfold unar_commutativity 
  norm_num 
  exact mt Eq.refl (show -4 ≠ -2 by norm_num)


theorem not_unar_associativity_alt : ¬ ∀ (a b c : ℝ), unar_associativity a b c := by
  intro h
  -- h is the hypothesis: ∀ a b c, unar_associativity a b c
  let a := 1.0
  let b := 2.0
  let c := 3.0
  specialize h a b c -- substitute the given values for a, b, c.
  unfold unar_associativity at h
  norm_num at h
  exact h -- Show a proof (here it is just the original claim, so fails!)


example : ¬(∀ a b c : ℝ, a - (b - c) = (a - b) - c) := by
  intro h
  let a := 1.0
  let b := 2.0
  let c := 3.0
  specialize h a b c
  norm_num at h
  exact h

example : ¬(∀ a b : ℝ, a - b = b - a) := by
  intro h
  let a := 1.0
  let b := 2.0
  specialize h a b
  norm_num at h
  exact h
