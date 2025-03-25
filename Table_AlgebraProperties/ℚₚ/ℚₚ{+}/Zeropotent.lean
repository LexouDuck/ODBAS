import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b c : ℚp p)

 def IsIdempotent (x : ℚp p) : Prop := x + x = x

 theorem zero_is_idempotent : IsIdempotent (0 : ℚp p) := by
  unfold IsIdempotent
  simp

 theorem only_zero_is_idempotent (x : ℚp p) (h : IsIdempotent x) : x = 0 := by
  unfold IsIdempotent at h
  have h1 : x + x - x = x - x := congr_arg (fun y => y - x) h
  simp at h1
  exact h1

 def IsAddNilpotent (x : ℚp p) : Prop :=
  ∃ n : ℕ, n > 0 ∧ (n : ℚp p) * x = 0

 theorem zero_is_add_nilpotent : IsAddNilpotent (0 : ℚp p) := by
  use 1
  constructor
  · norm_num
  · simp

 theorem only_zero_is_add_nilpotent (x : ℚp p) (h : IsAddNilpotent x) : x = 0 := by
  unfold IsAddNilpotent at h
  rcases h with ⟨n, hnpos, hnxeq0⟩
  have hnpos_Qp : (n : ℚp p) > 0 := Nat.cast_pos.mpr hnpos
  have hneq0 : (n : ℚp p) ≠ 0 := by
        exact ne_of_gt hnpos_Qp

  have : x = 0 := eq_zero_of_mul_eq_zero hneq0 hnxeq0
  exact this
