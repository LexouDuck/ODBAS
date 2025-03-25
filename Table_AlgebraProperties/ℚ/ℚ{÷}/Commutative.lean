import Mathlib.Data.Rat.Basic

def rat_division (a b : ℚ) : ℚ := a / b


example : ¬ ∀ (a b c : ℚ), rat_division (rat_division a b) c = rat_division a (rat_division b c) := by
  intro h
  -- Provide a counterexample: a = 1, b = 2, c = 3
  let a := (1 : ℚ)
  let b := (2 : ℚ)
  let c := (3 : ℚ)

  -- Now show that (a / b) / c ≠ a / (b / c) for these specific values.
  let lhs := rat_division (rat_division a b) c
  let rhs := rat_division a (rat_division b c)

  have lhs_val : lhs = (1 / 2) / 3 := rfl
  have rhs_val : rhs = 1 / (2 / 3) := rfl

  have lhs_val' : lhs = 1 / 6 := by
    rw [lhs_val]
    simp only [Rat.div_eq_mul_inv, Rat.mul_one, Rat.inv_intCast, Rat.mul_assoc, one_mul, Rat.one_mul]
    norm_num

  have rhs_val' : rhs = 3 / 2 := by
    rw [rhs_val]
    simp only [Rat.div_eq_mul_inv, Rat.mul_one, Rat.inv_intCast, Rat.mul_assoc, one_mul, Rat.one_mul]
    norm_num

  have h_neq : lhs ≠ rhs := by
    intro h_eq
    rw [lhs_val', rhs_val'] at h_eq
    have h_eq' : (1:ℚ) * (2:ℚ) = (3:ℚ) * (6:ℚ) := Rat.mul_eq_mul_iff_eq_eq_of_nonzero two_ne_zero two_ne_zero (Eq.symm h_eq)
    norm_num at h_eq'
    exact False.elim (Nat.ne_of_lt (by norm_num) h_eq')

  exact h_neq
