import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b c : ℚp p)
 def IsAddUnipotent (x : ℚp p) : Prop :=
  ∃ n : ℕ, n > 0 ∧ (n : ℚp p) * x = 0

 theorem zero_is_add_unipotent : IsAddUnipotent (0 : ℚp p) := by
  use 1  -- We can choose n = 1
  constructor
  · norm_num  -- Shows that 1 > 0
  · simp  -- Shows that (1:ℚp p) * 0 = 0

 theorem only_zero_is_add_unipotent (x : ℚp p) (h : IsAddUnipotent x) : x = 0 := by
  unfold IsAddUnipotent at h
  rcases h with ⟨n, hnpos, hnxeq0⟩
  have hnpos_Qp : (n : ℚp p) > 0 := Nat.cast_pos.mpr hnpos
  have hneq0 : (n: ℚp p) ≠ 0 := by
        exact ne_of_gt hnpos_Qp

  have : x = 0 := eq_zero_of_mul_eq_zero hneq0 hnxeq0
  exact this
