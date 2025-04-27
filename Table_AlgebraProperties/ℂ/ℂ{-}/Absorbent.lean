import Mathlib.Data.Complex.Basic

 example (a b c : ℂ) : (a - b) - c ≠ a - (b - c) := by
   intro h
   let a := 1
   let b := 2
   let c := 3
   have h1 : (a - b) - c = (1 - 2) - 3 := rfl
   have h2 : a - (b - c) = 1 - (2 - 3) := rfl
   have h3 : (1 - 2) - 3 = -1 - 3 := rfl
   have h4 : 1 - (2 - 3) = 1 - (-1) := rfl
   have h5 : -1 - 3 = -4 := rfl
   have h6 : 1 - (-1) = 2 := rfl
   rw [h1, h2, h3, h4, h5, h6] at h
   have h7 : -4 = 2 := h
   norm_num at h7


 example (a b : ℂ) : (a - b) - b ≠ a - (b - b) := by
   intro h
   -- Prove by contradiction. Assume (a - b) - b = a - (b - b)

   -- Rewrite both sides to a more simplified form using the `ring` tactic.
   have h1 : (a - b) - b = a - b - b := by ring
   have h2 : a - (b - b) = a - 0 := by ring
   have h3 : a - 0 = a := by ring
   rw [h1, h2, h3] at h

   -- h now says: a - b - b = a
   have h4 : a - b - b - a = a - a := by rw [h]
   have h5 : a - a = 0 := by ring
   rw [h5] at h4
   have h6 : -b - b = 0 := by
     simp at h4
     exact h4
   have h7 : -2 * b = 0 := by
     ring_nf at h6
     exact h6

   have h8 : b = 0 := by
     apply mul_eq_zero.mp h7
     right
     norm_num -- Show that -2 is not 0.

   --This only happens when b = 0
   have contra: b ≠ 1 := by
    intro hb
    rw [hb] at h8
    norm_num at h8

   apply contra
   exact h8
