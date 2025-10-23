import Mathlib.FieldTheory.Finite.Basic

-- Define right-semimedial property for a binary operation ○
def IsRightSemimedial {α : Type*} (op : α → α → α) : Prop :=
  ∀ x y z, op (op x y) z = op (op x z) y

variable {F : Type*} [Field F] [Fintype F]

-- Show that division in a field is right-semimedial
theorem division_rightSemimedial : IsRightSemimedial (· / · : F → F → F) := by
  intro x y z
  simp only [div_div]
  rw [mul_comm]
