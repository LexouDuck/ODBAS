import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Algebra.Ring.Regular

variable {p : ℕ} [Fact (Nat.Prime p)] (a b c : ℚ_[p])

def IsAddNilpotent (x : ℚ_[p]) : Prop :=
  ∃ n : ℕ, n > 0 ∧ (n : ℚ_[p]) * x = 0

theorem zero_is_add_nilpotent : IsAddNilpotent (0 : ℚ_[p]) := by
  use 1
  constructor
  · norm_num
  · simp

theorem only_zero_is_add_nilpotent (x : ℚ_[p]) (h : IsAddNilpotent x) : x = 0 := by
  obtain ⟨n, hnpos, hnx⟩ := h
  have : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hnpos)
  -- In a field, if a * x = 0 and a ≠ 0, then x = 0
  exact mul_eq_zero.mp hnx |>.resolve_left this
