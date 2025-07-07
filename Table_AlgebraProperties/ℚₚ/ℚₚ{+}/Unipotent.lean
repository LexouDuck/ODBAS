import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Algebra.Ring.Regular

variable {p : ℕ} [Fact (Nat.Prime p)] (a b c : ℚ_[p])

def IsAddUnipotent (x : ℚ_[p]) : Prop :=
  ∃ n : ℕ, n > 0 ∧ (n : ℚ_[p]) * x = 0

theorem zero_is_add_unipotent : IsAddUnipotent (0 : ℚ_[p]) := by
  use 1  -- We can choose n = 1
  constructor
  · norm_num  -- Shows that 1 > 0
  · simp  -- Shows that (1:ℚ_[p]) * 0 = 0

theorem only_zero_is_add_unipotent (x : ℚ_[p]) (h : IsAddUnipotent x) : x = 0 := by
  unfold IsAddUnipotent at h
  rcases h with ⟨n, hnpos, hnxeq0⟩
  -- Since p-adics form a field of characteristic 0, non-zero naturals are invertible
  have : IsUnit (n : ℚ_[p]) := by
    rw [isUnit_iff_ne_zero, Nat.cast_ne_zero]
    exact Nat.pos_iff_ne_zero.mp hnpos
  -- Therefore x must be zero
  exact mul_eq_zero.mp hnxeq0 |>.resolve_left this.ne_zero
