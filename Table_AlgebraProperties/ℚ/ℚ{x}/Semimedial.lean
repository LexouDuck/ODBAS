import Mathlib.Data.Rat.Basic

def S : Type := ℚ

def op (a b : S) : S := a - b

theorem semimedial_not_hold : ¬ ∀ (a b c d : S), (op (op a b) (op c d)) = (op (op a c) (op b d)) := by
  -- Provide a counterexample:
  let a := (1 : ℚ)
  let b := (2 : ℚ)
  let c := (3 : ℚ)
  let d := (4 : ℚ)

  -- Show that the equation is false for these values:
  have h : (op (op a b) (op c d)) ≠ (op (op a c) (op b d)) := by
    unfold op
    norm_num

  use a, b, c, d
  exact h
