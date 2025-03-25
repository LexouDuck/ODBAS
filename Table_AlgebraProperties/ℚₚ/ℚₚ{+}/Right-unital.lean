import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a : ℚp p)

 def IsRightAdditiveIdentity (e : ℚp p) : Prop :=
  ∀ a : ℚp p, a + e = a

 theorem zero_is_right_additive_identity : IsRightAdditiveIdentity (0 : ℚp p) := by
  unfold IsRightAdditiveIdentity
  intro a
  simp  -- This simplifies a + 0 to a

 -- Define the property of being a left additive identity:
 def IsLeftAdditiveIdentity (e : ℚp p) : Prop :=
  ∀ a : ℚp p, e + a = a

 -- Prove that 0 being a right additive identity implies it's a left one:
 theorem right_implies_left (h : IsRightAdditiveIdentity (0 : ℚp p)) :
   IsLeftAdditiveIdentity (0 : ℚp p) := by
  unfold IsRightAdditiveIdentity at h
  unfold IsLeftAdditiveIdentity
  intro a
  rw [add_comm 0 a]
  exact h a

 theorem zero_is_left_additive_identity : IsLeftAdditiveIdentity (0 : ℚp p) := by
   intro a
   simp
