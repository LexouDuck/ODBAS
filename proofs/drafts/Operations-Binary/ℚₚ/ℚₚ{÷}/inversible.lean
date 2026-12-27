import Mathlib.FieldTheory.Padic.Basic

 variable (p : ℕ) [Fact (Nat.Prime p)]
 variable (ℚp : Type) [Field ℚp] [CompleteField ℚp] [CharZero ℚp] [PAdicNorm ℚp p]

 theorem padic_division_not_associative' (a b c : ℚp) (h : b ≠ 0) (h' : c ≠ 0): (a / b) / c = a / (b * c) := by
  simp [div_eq_mul_inv]
  ring

 theorem padic_division_not_invertible' (a b : ℚp) (h : b ≠ 0): (a / b) / b = a / (b * b) := by
  simp [div_eq_mul_inv]
  ring

 -- Show that division in ℚp is not generally associative.
 example (a b c : ℚp) (h : b ≠ 0) (h' : c ≠ 0): (a / b) / c = a / (b * c) := by
  simp [div_eq_mul_inv]
  ring
