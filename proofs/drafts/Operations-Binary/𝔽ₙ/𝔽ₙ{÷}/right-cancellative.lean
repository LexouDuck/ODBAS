import Mathlib.FieldTheory.Finite.Basic

-- Right-algebraic properties
def IsRightUnar {F : Type*} [Field F] (x : F) : Prop :=
  x ≠ 0 → x / x = 1

def IsRightCancellative {F : Type*} [Field F] (op : F → F → F) : Prop :=
  ∀ x y z, z ≠ 0 → op x z = op y z → x = y

def IsRightSemimedial {F : Type*} [Field F] (op : F → F → F) : Prop :=
  ∀ x y z, op (op x y) z = op (op x z) y

variable {F : Type*} [Field F] [Fintype F]

theorem division_right_properties (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsRightUnar a ∧ IsRightUnar b ∧
    IsRightCancellative (· / · : F → F → F) ∧
    IsRightSemimedial (· / · : F → F → F) := by
  -- Right-unar for a
  constructor
  · intro _; exact div_self ha
  -- Right-unar for b
  constructor
  · intro _; exact div_self hb
  -- Right-cancellative
  constructor
  · intro x y z hz h
    -- multiply both sides by z to cancel
    rw [← mul_div_cancel x z hz, ← mul_div_cancel y z hz] at h
    exact h
  -- Right-semimedial
  intro x y z
  simp only [div_div]
  rw [mul_comm]
end
