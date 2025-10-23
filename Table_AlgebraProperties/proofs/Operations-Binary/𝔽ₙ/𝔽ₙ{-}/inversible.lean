import Mathlib.Algebra.Field.Basic

variable {F : Type*} [Field F]

/-- The product of any nonzero element and its inverse is 1 -/
@[simp] lemma mul_inv (a : F) (h : a ≠ 0) : a * a⁻¹ = 1 :=
  mul_inv_cancel h

/-- Inverses in a field are unique -/
lemma unique_inverse (a : F) (h : a ≠ 0) (a_inv b_inv : F) 
    (ha : a * a_inv = 1) (hb : a * b_inv = 1) : a_inv = b_inv := by
  calc
    a_inv = 1 * a_inv       := by rw [one_mul]
    _     = (a * b_inv) * a_inv := by rw [←hb]
    _     = a * (b_inv * a_inv) := by rw [mul_assoc]
    _     = b_inv * (a * a_inv) := by rw [mul_comm b_inv, ←mul_assoc]
    _     = b_inv * 1           := by rw [ha]
    _     = b_inv               := by rw [mul_one]
