import Mathlib.Data.Complex.Basic

variable (a b : ℂ)

theorem addition_is_commutative : a + b = b + a := by
  apply Complex.add_comm

theorem addition_is_associative (a b c : ℂ) : a + (b + c) = (a + b) + c := by
  apply Complex.add_assoc
