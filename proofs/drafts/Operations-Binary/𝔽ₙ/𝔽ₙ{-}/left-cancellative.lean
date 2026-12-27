import Mathlib.Data.Int.Basic

theorem subtraction_implication {a b c : ℤ} : (a - b = a - c) → (b = c) := by
  intro h
  -- More direct approach using algebraic manipulation
  rw [← sub_right_inj (a := a), sub_sub, sub_sub] at h
  exact neg_injective h

/-- Alternative proof using the cancelation property directly -/
theorem subtraction_implication' {a b c : ℤ} : (a - b = a - c) → (b = c) :=
  sub_right_inj.mp

/-- Yet another version showing the equivalence -/
theorem sub_eq_sub_iff_eq : a - b = a - c ↔ b = c :=
  sub_right_inj
