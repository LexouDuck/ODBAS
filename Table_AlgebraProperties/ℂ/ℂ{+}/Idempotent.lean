import Mathlib.Data.Complex.Basic

 variable (a b c : ℂ)


 def IsIdempotent (x : ℂ) : Prop :=
  x + x = x

 theorem zero_is_idempotent : IsIdempotent (0 : ℂ) := by
  unfold IsIdempotent
  simp  -- Uses the fact that 0 + 0 = 0

 theorem only_zero_is_idempotent (x : ℂ) (h : IsIdempotent x) : x = 0 := by
  unfold IsIdempotent at h
  have h1 : x + x - x = x - x := congr_arg (fun y => y - x) h -- subtracting x from both sides of h.
  simp at h1  -- simplify h1 to x = 0
  exact h1     -- we are done


 theorem only_zero_is_idempotent' (h : IsIdempotent x) : x = 0 := by
  unfold IsIdempotent at h
  have : (2 : ℂ) - 1 ≠ 0 := by
    norm_num
  have h1 : (2 : ℂ) * x - x = 0 := by
    rw [← h]
    simp
  exact eq_zero_of_mul_eq_zero this h1
