 import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b : ℚp p)

 -- Define the property of being a LEFT-absorbent element for subtraction.
 -- z is a LEFT-absorbent if z - a = z for ALL a.

 def IsLeftAbsorbentForSubtraction (z : ℚp p) : Prop :=
  ∀ a : ℚp p, z - a = z

 -- Claim: There is NO left-absorbent element for subtraction in ℚp p.

  theorem no_left_absorbent_for_subtraction : ∀ z : ℚp p, ¬ IsLeftAbsorbentForSubtraction z := by
  intro z  -- Let z be an arbitrary element in ℚp p
  intro h

  -- Choose a specific value for a: a = 0.  This often works well with identities.
  let a : ℚp p := 0

  -- Apply the left-absorbent property assumption: z - a = z
  have h1 : z - (0 : ℚp p) = z := h a

  -- Simplify using our specific value: z - 0 = z
  have h2 : z - (0 : ℚp p) = z := by
    unfold a at h1
    exact h1

  let a' : ℚp p := z
  have h3 : z - (z : ℚp p) = z := h a'

  -- Simplify: 0 = z
  have h4 : (0 : ℚp p) = z := by
    unfold a' at h3
    simp at h3
    exact h3
