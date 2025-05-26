import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b : ℚp p)
 -- z is a RIGHT-absorbent if a - z = z for ALL a.

 def IsRightAbsorbentForSubtraction (z : ℚp p) : Prop :=
  ∀ a : ℚp p, a - z = z
  theorem no_right_absorbent_for_subtraction : ∀ z : ℚp p, ¬ IsRightAbsorbentForSubtraction z := by
  intro z  -- Let z be an arbitrary element in ℚp p

  intro h  -- Assume z IS a right-absorbent element. This is our hypothesis.

  -- Choose a specific value for a: a = z.  This often works well with identities.
  let a : ℚp p := z

  -- Apply the right-absorbent property assumption: a - z = z
  have h1 : a - (z : ℚp p) = z := h a

  -- Simplify using our specific value: z - z = z
  have h2 : (z : ℚp p) - (z : ℚp p) = z := by
    unfold a at h1
    exact h1

  -- Simplify further: 0 = z
  have h3 : (0 : ℚp p) = z := by
    simp at h2
    exact h2
  -- Have a = z, so choose a different value, let it be 2z.
  let a' : ℚp p := 2 * z
  have h4 : a' - z = z := h a'
  have h5: 2 * z - z = z := by
      unfold a' at h4
      exact h4
  have h6 : z = z := by
      simp at h5
      exact h5

  --We cannot assume that z = 0 so assume that it isn't z ≠ 0
  have h7 : z ≠ 0 := by
      intro h
      contradiction

  exact False.elim (h7 h3)
