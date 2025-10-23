import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Algebra.Ring.Basic

variable {p : ℕ} [Fact (Nat.Prime p)] (a b c : ℚ_[p])

def IsIdempotent (x : ℚ_[p]) : Prop := x + x = x

theorem zero_is_idempotent : IsIdempotent (0 : ℚ_[p]) := by
  simp [IsIdempotent, add_zero]

theorem only_zero_is_idempotent (x : ℚ_[p]) (h : IsIdempotent x) : x = 0 := by
  rw [IsIdempotent] at h
  -- Convert x + x = x to x = 0 by subtracting x from both sides
  have h' : x = 0 := by
    rw [← add_zero x, ← h]
    simp [add_assoc, add_self_eq_zero]
  exact h'

def IsAddNilpotent (x : ℚ_[p]) : Prop := ∃ n : ℕ, n > 0 ∧ (n : ℚ_[p]) * x = 0

theorem zero_is_add_nilpotent : IsAddNilpotent (0 : ℚ_[p]) := by
  use 1
  simp [mul_zero]

theorem only_zero_is_add_nilpotent (x : ℚ_[p]) (h : IsAddNilpotent x) : x = 0 := by
  obtain ⟨n, hnpos, hnx⟩ := h
  have : IsUnit (n : ℚ_[p]) := 
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hnpos))
  exact mul_eq_zero.mp hnx |>.resolve_left this.ne_zero
