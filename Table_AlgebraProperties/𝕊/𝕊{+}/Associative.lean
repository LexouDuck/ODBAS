import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic


def Ring := Matrix (Fin 4) (Fin 4) ℝ  -- 4x4 Matrices. (Fin 4) has 4 elements. Fin 16 will be 16x16
-- Note: While it says Fin 4, this is just to be succinct, Fin 16 will create a 16x16 matrix, thus resulting in a "real sedenion ring"

instance : Mul MyRing where
  mul := Matrix.mul

instance : Add MyRing where
  add := Matrix.add

instance : Neg MyRing where
  neg := Matrix.neg

instance : Zero MyRing where
  zero := 0

instance : One MyRing where
  one := 1

instance : AddCommGroup MyRing where
  add := Add.add
  add_assoc := by
    intro a b c
    simp [Add.add]
    apply Matrix.add_assoc
  zero := Zero.zero
  add_zero := by
    intro a
    simp [Zero.zero, Add.add]
    apply Matrix.add_zero
  zero_add := by
    intro a
    simp [Zero.zero, Add.add]
    apply Matrix.zero_add
  neg := Neg.neg
  add_left_neg := by
    intro a
    simp [Neg.neg, Add.add]
    apply Matrix.add_left_neg
  add_comm := by
    intro a b
    simp [Add.add]
    apply Matrix.add_comm

instance : AssocRing MyRing where
  mul_add := by
    intro a b c
    simp [Mul.mul, Add.add]
    apply Matrix.mul_add
  add_mul := by
    intro a b c
    simp [Mul.mul, Add.add]
    apply Matrix.add_mul
  mul_assoc := by
    intro a b c
    simp [Mul.mul]
    apply Matrix.mul_assoc
  one_mul := by
    intro a
    simp [Mul.mul, One.one]
    apply Matrix.one_mul
  mul_one := by
    intro a
    simp [Mul.mul, One.one]
    apply Matrix.mul_one

-- Examples:
def m1 : MyRing := Matrix.ofFn (fun i j => (i.val + j.val : ℝ))
def m2 : MyRing := Matrix.ofFn (fun i j => (i.val * j.val : ℝ))

#eval m1 * m2
#eval m2 * m1 --not commutative!
#eval (m1*m2) * m1 = m1 * (m2*m1)
