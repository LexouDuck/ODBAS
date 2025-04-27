import Mathlib.Data.Complex.Basic

 -- Case 1: (a - b) - b = a - (b - b)
 theorem complex_sub_cancel_right (a b : ℂ) : (a - b) - b = a - (b - b) := by
   ring

 -- Case 2: (a - b) - c = a - (b - c)  (This is NOT generally true.  Subtraction is NOT associative.)
 theorem complex_sub_not_cancel_general (a b c : ℂ) : (a - b) - c ≠ a - (b - c) := by
   intro h
   --Proof by contradiction
   --Assume (a - b) - c = a - (b - c)

   have h1: (a - b) - c = a - b - c := by ring
   have h2: a - (b - c) = a - b + c := by ring

   rw[h1] at h
   rw[h2] at h

   --Now h is a - b - c = a - b + c

   have h3 : (a - b - c) - (a - b) = (a - b + c) - (a - b) := by rw [h]

   simp at h3

   have h4: -c = c := by
    rw [sub_eq_add_neg, sub_eq_add_neg] at h3
    simp at h3
    exact h3

   --If -c = c, then c must be 0.  But we can choose c such that it isn't 0.
   have h5: c = 0 := by
    have h6: c + c = 0 := by
      linarith [add_eq_zero_iff_eq_neg.mpr h4]

    exact add_eq_zero_iff_eq_neg.mp h6

 
   have hcontra: c ≠ 0 := by
    intro hc
    apply Complex.no_confusion
    exact hc

   exact hcontra h5

 -- Alternatively, show that (a - b) - c = a - (b + c)
 theorem complex_sub_associativity (a b c : ℂ) : (a - b) - c = a - (b + c) := by
   ring
