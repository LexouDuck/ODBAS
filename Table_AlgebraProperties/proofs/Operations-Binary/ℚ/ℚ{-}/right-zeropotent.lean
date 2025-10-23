def S : Type := ℚ

def op (a b : S) : S := a - b

def right_zero_potent (a b : S) : Prop := (op (op a b) b) = (op a b)

example : ¬ ∀ a b : S, right_zero_potent a b := by
  intro h

  -- rational numbers for a and b.
  let a := 1
  let b := 1

  -- If right_zero_potent holds for all a and b, it holds for these specific values:
  have h_ab := h a b
 
  unfold right_zero_potent at h_ab
  unfold op at h_ab
  -- Now h_ab says: (1 - 1) - 1 = 1 - 1

  let lhs : ℚ := (1 - 1) - 1
  let rhs : ℚ := 1 - 1
  have lhs_eq_neg_one : lhs = -1 := by
    simp
  have rhs_eq_zero : rhs = 0 := by
    simp
  have contra : (-1 : ℚ) = 0 := by
    rw [← lhs_eq_neg_one, ← rhs_eq_zero]
    exact h_ab
  -- Then, we use contra to derive False:
  exact qed.fun_property_inv_of contra (show Int, from (-1))
