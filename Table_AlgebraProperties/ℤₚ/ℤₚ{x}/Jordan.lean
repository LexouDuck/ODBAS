import Mathlib.Data.ZMod.Basic


theorem zmod_mul_jordan_identity' (p : ℕ) (x y : ZMod p) : (x * y) * (x * x) = x * (y * (x * x)) := by
  apply ZMod.nat_cast_inj.mp
  simp [Nat.cast_mul]
  have h1 : (x * y) * (x * x) = x * (y * (x * x)) :=
    calc
      (x * y) * (x * x) = ((x * y) * x) * x := by apply mul_assoc (x * y) x x
      _ = (x * (y * x)) * x := by rw [mul_assoc x y x]
      _ = x * (y * (x * x)) := by rw [mul_assoc y x x]
  exact h1
