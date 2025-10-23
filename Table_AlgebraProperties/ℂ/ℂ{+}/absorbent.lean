import Mathlib.Data.Complex.Basic

variable (a b c : ℂ)

def IsMulAbsorbingElement (z : ℂ) : Prop :=
  ∀ a : ℂ, a * z = z

theorem zero_is_mul_absorbing : IsMulAbsorbingElement (0 : ℂ) := by
  unfold IsMulAbsorbingElement
  intro a
  simp

theorem only_zero_is_mul_absorbing (z : ℂ) (h : IsMulAbsorbingElement z) : z = 0 := by
  specialize h 1
  exact Eq.symm h
