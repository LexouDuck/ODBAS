import Mathlib.Data.Qadic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)] (a b : ℚp p)

 -- Define the property of being an absorbent element for subtraction.
 -- In this case, we'll test if 0 is absorbent for subtraction
 def IsAbsorbentForSubtraction (z : ℚp p) : Prop :=
  ∀ a : ℚp p, a - z = z

 theorem zero_is_not_absorbent_for_subtraction : ¬ IsAbsorbentForSubtraction (0 : ℚp p) := by
  unfold IsAbsorbentForSubtraction
  intro h  -- Assume 0 IS absorbent for subtraction: a - 0 = 0 for all a

  -- Choose a specific value for a: let a = 1
  let a : ℚp p := 1

  -- Apply the absorbent property assumption: a - 0 = 0
  have h1 : a - (0 : ℚp p) = (0 : ℚp p) := h a

  -- Simplify using our specific value: 1 - 0 = 0
  have h2 : (1 : ℚp p) - (0 : ℚp p) = (0 : ℚp p) := by
    unfold a at h1
    exact h1

  -- Simplify further: 1 = 0
  have h3 : (1 : ℚp p) = 0 := by
    simp at h2
    exact h2

  -- We know that 1 ≠ 0
  have h4 : (1 : ℚp p) ≠ 0 := by
    norm_num
  exact False.elim (h4 h3)
