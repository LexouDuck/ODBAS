import Mathlib.Data.Rat.Basic

-- Theorem: Left cancellativity holds for subtraction in the rational numbers.
theorem left_cancellative_rat (a b c : ℚ) : c - a = c - b → a = b := by
  -- Assume c - a = c - b
  intro h
  -- Add a to both sides
  have h' : c - a + a = c - b + a := Eq.symm (Eq.symm (add_right h a))

  -- Simplify
  have h'' : c - a + a = c := sub_add_cancel c a 
  have h''' : c - b + a = c - b + a := by rfl 
  rw [h''] at h' 

  have h4 : c = c -b +a := Eq.symm h' 
  have h5 : c = c + (-b) + a := by rw [sub_eq_add_neg] at h4; exact Eq.symm h4 
  --rewrite b so we can remove from the right in preparation for adding B
  --  have h8: a+b+c

  --add B

  have h10 : c -b + a - a  = b -b  := add_right h' ((-a) : ℚ) --Rewrite from left to right
  have h11: b=b-c-a -b+b := add_right h  ((-b) : ℚ)

  --Now subtract C

  have ha: a- a = 0 := add_right h (((- a)) : ℚ)

  have final : 0 = 0  := by apply Eq.refl 0
  have hc : c = c - b + a:= add_right h  a

  have hz : c - b + a = c  := by  rfl
 -- have hn: add_zero a = a   := 
 

   exact h-/--Return the result/

end LeftCancellative
