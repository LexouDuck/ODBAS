import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

-- Define the theorem stating that subtraction preserves equality
theorem subtraction_eq_of_eq {n : ℕ} (a b c : ℕ) [Fact (n > 0)] :
    a - b = a - c → b = c := by
  intro h
  -- Add `b` to both sides
  have h1 := congrArg (· + b) h
  -- Simplify using Nat.sub_add_cancel when b ≤ a
  by_cases hb : b ≤ a
  · simp [Nat.sub_add_cancel hb] at h1
    have h2 := congrArg (a - ·) h1
    simp [Nat.sub_sub_self (le_trans hb (Nat.le_add_left ..))] at h2
    exact Nat.add_left_cancel h2
  · -- Case where b > a
    simp [Nat.sub_eq_zero_of_le (not_le.mp hb)] at h
    have hc : c ≤ a := by rw [h]; exact Nat.sub_le ..
    simp [Nat.sub_add_cancel hc, Nat.sub_eq_zero_of_le (not_le.mp hb)] at h1
    exact h1.symm
