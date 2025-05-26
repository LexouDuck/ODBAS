import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a : ℚp p)

 -- (the identity element, 0 in this case) such that a - 0 = a for all a ∈ ℚₚ.  Note that 0 - a = -a
 def IsSubtractiveIdentity (e : ℚp p) : Prop :=
  ∀ a : ℚp p, a - e = a

 --  Note:  0 is the identity for subtraction, not a.  a-0 = a, but 0-a = -a
 theorem zero_is_subtractive_identity : IsSubtractiveIdentity (0 : ℚp p) := by
  unfold IsSubtractiveIdentity
  intro a
  simp -- This tactic simplifies a - 0 to a
  -- alternatively, we could do:
  --exact Eq.refl a
 theorem zero_is_subtractive_identity' : IsSubtractiveIdentity (0 : ℚp p) := by
   unfold IsSubtractiveIdentity
   intro a
   exact Eq.refl a

 theorem zero_is_subtractive_identity'' : IsSubtractiveIdentity (0 : ℚp p) := by
   intro a
   exact Eq.refl (a - 0)

 -- Examples showing a - 0 = a directly (which are consequences of the theorem above)
 example : a - 0 = a := by simp
