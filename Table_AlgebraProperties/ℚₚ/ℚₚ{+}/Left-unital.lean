import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a : ℚp p)
 -- (the identity element, 0 in this case) such that a + 0 = a and 0 + a = a for all a ∈ ℚₚ.


 -- Additive Identity (0) in ℚₚ:
 def IsAdditiveIdentity (e : ℚp p) : Prop :=
  ∀ a : ℚp p, a + e = a ∧ e + a = a
 theorem zero_is_additive_identity : IsAdditiveIdentity (0 : ℚp p) := by
  unfold IsAdditiveIdentity
  intro a
  simp -- This tactic simplifies a + 0 to a and 0 + a to a

 theorem zero_is_additive_identity' : IsAdditiveIdentity (0 : ℚp p) := by
   unfold IsAdditiveIdentity
   intro a
   constructor
   · exact Eq.refl a
   · exact Eq.refl a

 theorem zero_is_additive_identity'' : IsAdditiveIdentity (0 : ℚp p) := by
   intro a
   exact and_self (Eq.refl a)

 example : a + 0 = a := by simp
 example : 0 + a = a := by simp
