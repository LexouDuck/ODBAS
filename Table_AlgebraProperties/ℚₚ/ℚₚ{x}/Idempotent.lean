import Mathlib.Data.Qadic.Basic

variable (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℚp p)

def IsIdempotent (x : ℚp p) : Prop :=
  x * x = x

theorem zero_is_Idempotent_number : IsIdempotent (0 : ℚp p) := by
  unfold IsIdempotent
  simp

theorem one_is_Idempotent_number : IsIdempotent (1 : ℚp p) := by
  unfold IsIdempotent
  simp

theorem two_is_not_Idempotent_number : ¬IsIdempotent (2 : ℚp p) := by
  unfold IsIdempotent
  simp
  norm_num
