import Mathlib.Data.Complex.Basic

 variable (a b c : ℂ)


 def IsAddUnipotent (x : ℂ) : Prop :=
  ∃ n : ℕ, n > 0 ∧ (n : ℂ) * x = 0


 theorem zero_is_add_unipotent : IsAddUnipotent (0 : ℂ) := by
  use 1  -- n = 1
  constructor
  · norm_num  -- 1 > 0
  · simp  -- 1 * 0 = 0

 theorem only_zero_is_add_unipotent (x : ℂ) (h : IsAddUnipotent x) : x = 0 := by
  unfold IsAddUnipotent at h
  rcases h with ⟨n, hnpos, hnxeq0⟩  -- get our n, hpos, and n*x=0
  have hnpos_C : (n : ℂ) > 0 := Nat.cast_pos.mpr hnpos --We now need to prove n != 0
  have hneq0 : (n : ℂ) ≠ 0 := by
        exact ne_of_gt hnpos_C
  have : x = 0 := eq_zero_of_mul_eq_zero hneq0 hnxeq0 --We have a != 0 and a * x = 0, therefore x = 0.
  exact this --Thus x = 0
