import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b c : ℚp p)

 def IsAddNilpotent (x : ℚp p) : Prop :=
  ∃ n : ℕ, n > 0 ∧ (n : ℚp p) * x = 0
 theorem zero_is_add_nilpotent : IsAddNilpotent (0 : ℚp p) := by
  use 1  -- Choose n = 1
  constructor
  · norm_num  -- Show 1 > 0
  · simp  -- Show (1:ℚp p) * 0 = 0

 theorem only_zero_is_add_nilpotent (x : ℚp p) (h : IsAddNilpotent x) : x = 0 := by
  unfold IsAddNilpotent at h
  rcases h with ⟨n, hnpos, hnxeq0⟩
  have hnpos_Qp : (n : ℚp p) > 0 := Nat.cast_pos.mpr hnpos  --Show n > 0 in ℚp
  have hneq0 : (n : ℚp p) ≠ 0 := by  -- The zero element does not equal n.
        exact ne_of_gt hnpos_Qp

  have : x = 0 := eq_zero_of_mul_eq_zero hneq0 hnxeq0
  exact this --Therefore only 0 is nilpotent
