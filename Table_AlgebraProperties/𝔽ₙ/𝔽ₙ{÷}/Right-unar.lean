import Mathlib.FieldTheory.Finite.Basic

-- Right-unar definition
def IsRightUnar {F : Type*} [Field F] (x : F) : Prop :=
  x ≠ 0 → x / x = 1

variable {F : Type*} [Field F] [Fintype F]

-- Every element of 𝔽ₙ is right-unar
theorem all_rightUnar (a : F) : IsRightUnar a := by
  intro ha
  exact div_self ha

-- Division preserves right-unar outputs
theorem division_rightUnar (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a / a) = (b / b) ∧ IsRightUnar (a / a) ∧ IsRightUnar (b / b) := by
  constructor
  · rw [div_self ha, div_self hb]
  constructor
