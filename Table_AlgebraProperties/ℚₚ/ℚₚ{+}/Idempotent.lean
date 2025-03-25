import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (x : ℚp p)

 def IsIdempotent (x : ℚp p) : Prop :=
  x + x = x
 theorem zero_is_idempotent : IsIdempotent (0 : ℚp p) := by
  unfold IsIdempotent
  simp  -- Simplifies 0 + 0 = 0
 theorem only_zero_is_idempotent (h : IsIdempotent x) : x = 0 := by
  unfold IsIdempotent at h
  -- h is x + x = x, which can be written as 2 * x = x
  have h1 : 2 * x = x := h  -- Rewriting for clarity. This step is technically optional.
  -- subtract x from both sides
  have h2 : 2 * x - x = x - x := congr_arg (fun y : ℚp p => y - x) h1
  simp at h2 -- Simplify both sides.  Gets 2 * x - x = 0
  have h3 : x = 0 := by
   linear_combination h2  --This does the algebraic manipulation to reduce x = 0
  exact h3

 theorem only_zero_is_idempotent' (h : IsIdempotent x) : x = 0 := by
    unfold IsIdempotent at h
    have h1 : 2 * x = x := h
    have : (2 : ℚp p) - 1 ≠ 0 := by
        simp
        norm_cast
        norm_num

    have h2 : ((2: ℚp p) - 1) * x = 0 := by
     rw [← h1]
     simp

    have h3 : x = 0 := eq_zero_of_mul_eq_zero this h2
    exact h3

 theorem only_zero_is_idempotent'' (h : IsIdempotent x) : x = 0 := by
    unfold IsIdempotent at h
    have : (2 : ℚp p) - 1 ≠ 0 := by
        simp
        norm_cast
        norm_num
    exact eq_zero_of_mul_eq_zero this ((ring.mul_sub_one (ℚp p) x).mpr h)
