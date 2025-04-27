import Mathlib.Data.Complex.Basic

 variable (a b c : ℂ)

 def IsAddNilpotent (x : ℂ) : Prop :=
  ∃ n : ℕ, n > 0 ∧ (n : ℂ) * x = 0

 theorem zero_is_add_nilpotent : IsAddNilpotent (0 : ℂ) := by
  use 1  -- Take n = 1
  constructor
  · norm_num  -- 1 > 0
  · simp  -- 1 * 0 = 0


 theorem only_zero_is_add_nilpotent (x : ℂ) (h : IsAddNilpotent x) : x = 0 := by
  unfold IsAddNilpotent at h
  rcases h with ⟨n, hnpos, hnxeq0⟩
  have hnpos_C : (n : ℂ) > 0 := Nat.cast_pos.mpr hnpos
  have hneq0 : (n : ℂ) ≠ 0 := by
        exact ne_of_gt hnpos_C

  have : x = 0 := eq_zero_of_mul_eq_zero hneq0 hnxeq0  --if n * x = 0 and n != 0 then x = 0
  exact this
