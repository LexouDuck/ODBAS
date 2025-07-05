import Mathlib.NumberTheory.Padics.PadicNumbers

variable (p : ℕ) [Fact (Nat.Prime p)]

def IsIdempotent (x : ℚ_[p]) : Prop :=
  x + x = x

theorem zero_is_idempotent : IsIdempotent p (0 : ℚ_[p]) := by
  unfold IsIdempotent
  simp

theorem only_zero_is_idempotent (x : ℚ_[p]) (h : IsIdempotent p x) : x = 0 := by
  unfold IsIdempotent at h
  rw [two_mul'] at h
  have h1 : 2 * x - x = x - x := congr_arg (fun y : ℚ_[p] => y - x) h
  simp at h1
  exact sub_eq_zero.mp h1

theorem only_zero_is_idempotent' (x : ℚ_[p]) (h : IsIdempotent p x) : x = 0 := by
  unfold IsIdempotent at h
  rw [two_mul'] at h
  have : (2 : ℚ_[p]) - 1 ≠ 0 := by
    simp; norm_cast; norm_num
  have h2 : (2 : ℚ_[p]) * x - x = 0 := by
    rw [sub_self x]
    exact sub_eq_zero.mpr h
  rw [← sub_one] at h2
  exact (mul_eq_zero.mp h2).resolve_left this

theorem only_zero_is_idempotent'' (x : ℚ_[p]) (h : IsIdempotent p x) : x = 0 := by
  unfold IsIdempotent at h
  rw [two_mul'] at h
  have : (2 : ℚ_[p]) - 1 ≠ 0 := by
    simp; norm_cast; norm_num
  have h2 : (2 : ℚ_[p]) * x - x = 0 := by
    rw [sub_self x]
    exact sub_eq_zero.mpr h
  rw [← sub_one] at h2
  exact (mul_eq_zero.mp h2).resolve_left this

theorem two_mul' (x : ℚ_[p]) : 2 * x = x + x := by
  ring
