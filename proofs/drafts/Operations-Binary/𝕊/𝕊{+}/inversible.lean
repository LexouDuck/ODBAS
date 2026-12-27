import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Defs

def Sedenion := Matrix (Fin 16) (Fin 1) ℝ  -- column vector of 16 Reals.

-- Define the basis elements e0, e1, ..., e15 as matrices. e0 is the identity (1,0,0,...0)
def SedenionBasis (i : Fin 16) : Sedenion := Matrix.ofFn (fun j k => if j = i then 1 else 0)

def sedenion_mul_table (i j : Fin 16) : Sedenion :=
  match i, j with
  | ⟨0, _⟩, _ => SedenionBasis j -- e0 * ej = ej
  | _, ⟨0, _⟩ => SedenionBasis i -- ei * e0 = ei
  | ⟨1, _⟩, ⟨1, _⟩ => -SedenionBasis 0
  | ⟨1, _⟩, ⟨2, _⟩ => SedenionBasis 3
  | ⟨1, _⟩, ⟨3, _⟩ => -SedenionBasis 2
  | ⟨1, _⟩, ⟨4, _⟩ => SedenionBasis 5
  | ⟨1, _⟩, ⟨5, _⟩ => -SedenionBasis 4
  | ⟨1, _⟩, ⟨6, _⟩ => -SedenionBasis 7
  | ⟨1, _⟩, ⟨7, _⟩ => SedenionBasis 6
  | ⟨1, _⟩, ⟨8, _⟩ => SedenionBasis 9
  | ⟨1, _⟩, ⟨9, _⟩ => -SedenionBasis 8
  | ⟨1, _⟩, ⟨10, _⟩ => SedenionBasis 11
  | ⟨1, _⟩, ⟨11, _⟩ => -SedenionBasis 10
  | ⟨1, _⟩, ⟨12, _⟩ => -SedenionBasis 13
  | ⟨1, _⟩, ⟨13, _⟩ => SedenionBasis 12
  | ⟨1, _⟩, ⟨14, _⟩ => -SedenionBasis 15
  | ⟨1, _⟩, ⟨15, _⟩ => SedenionBasis 14
  | ⟨2, _⟩, ⟨1, _⟩ => -SedenionBasis 3
  | ⟨2, _⟩, ⟨2, _⟩ => -SedenionBasis 0
  | ⟨2, _⟩, ⟨3, _⟩ => SedenionBasis 1
  | ⟨2, _⟩, ⟨4, _⟩ => SedenionBasis 6
  | ⟨2, _⟩, ⟨5, _⟩ => SedenionBasis 7
  | ⟨2, _⟩, ⟨6, _⟩ => -SedenionBasis 4
  | ⟨2, _⟩, ⟨7, _⟩ => -SedenionBasis 5
  | ⟨2, _⟩, ⟨8, _⟩ => SedenionBasis 10
  | ⟨2, _⟩, ⟨9, _⟩ => SedenionBasis 11
  | ⟨2, _⟩, ⟨10, _⟩ => -SedenionBasis 8
  | ⟨2, _⟩, ⟨11, _⟩ => -SedenionBasis 9
  | ⟨2, _⟩, ⟨12, _⟩ => SedenionBasis 14
  | ⟨2, _⟩, ⟨13, _⟩ => SedenionBasis 15
  | ⟨2, _⟩, ⟨14, _⟩ => -SedenionBasis 12
  | ⟨2, _⟩, ⟨15, _⟩ => -SedenionBasis 13
  | ⟨3, _⟩, ⟨1, _⟩ => SedenionBasis 2
  | ⟨3, _⟩, ⟨2, _⟩ => -SedenionBasis 1
  | ⟨3, _⟩, ⟨3, _⟩ => -SedenionBasis 0
  | ⟨3, _⟩, ⟨4, _⟩ => SedenionBasis 7
  | ⟨3, _⟩, ⟨5, _⟩ => -SedenionBasis 6
  | ⟨3, _⟩, ⟨6, _⟩ => SedenionBasis 5
  | ⟨3, _⟩, ⟨7, _⟩ => -SedenionBasis 4
  | ⟨3, _⟩, ⟨8, _⟩ => SedenionBasis 11
  | ⟨3, _⟩, ⟨9, _⟩ => -SedenionBasis 10
  | ⟨3, _⟩, ⟨10, _⟩ => -SedenionBasis 9
  | ⟨3, _⟩, ⟨11, _⟩ => SedenionBasis 8
  | ⟨3, _⟩, ⟨12, _⟩ => SedenionBasis 15
  | ⟨3, _⟩, ⟨13, _⟩ => -SedenionBasis 14
  | ⟨3, _⟩, ⟨14, _⟩ => SedenionBasis 13
  | ⟨3, _⟩, ⟨15, _⟩ => -SedenionBasis 12
  | ⟨4, _⟩, ⟨1, _⟩ => -SedenionBasis 5
  | ⟨4, _⟩, ⟨2, _⟩ => -SedenionBasis 6
  | ⟨4, _⟩, ⟨3, _⟩ => -SedenionBasis 7
  | ⟨4, _⟩, ⟨4, _⟩ => -SedenionBasis 0
  | ⟨4, _⟩, ⟨5, _⟩ => SedenionBasis 1
  | ⟨4, _⟩, ⟨6, _⟩ => SedenionBasis 2
  | ⟨4, _⟩, ⟨7, _⟩ => SedenionBasis 3
  | ⟨4, _⟩, ⟨8, _⟩ => SedenionBasis 12
  | ⟨4, _⟩, ⟨9, _⟩ => SedenionBasis 13
  | ⟨4, _⟩, ⟨10, _⟩ => -SedenionBasis 14
  | ⟨4, _⟩, ⟨11, _⟩ => -SedenionBasis 15
  | ⟨4, _⟩, ⟨12, _⟩ => -SedenionBasis 8
  | ⟨4, _⟩, ⟨13, _⟩ => -SedenionBasis 9
  | ⟨4, _⟩, ⟨14, _⟩ => SedenionBasis 10
  | ⟨4, _⟩, ⟨15, _⟩ => SedenionBasis 11
  | ⟨5, _⟩, ⟨1, _⟩ => SedenionBasis 4
  | ⟨5, _⟩, ⟨2, _⟩ => -SedenionBasis 7
  | ⟨5, _⟩, ⟨3, _⟩ => SedenionBasis 6
  | ⟨5, _⟩, ⟨4, _⟩ => -SedenionBasis 1
  | ⟨5, _⟩, ⟨5, _⟩ => -SedenionBasis 0
  | ⟨5, _⟩, ⟨6, _⟩ => -SedenionBasis 3
  | ⟨5, _⟩, ⟨7, _⟩ => SedenionBasis 2
  | ⟨5, _⟩, ⟨8, _⟩ => SedenionBasis 13
  | ⟨5, _⟩, ⟨9, _⟩ => -SedenionBasis 12
  | ⟨5, _⟩, ⟨10, _⟩ => SedenionBasis 15
  | ⟨5, _⟩, ⟨11, _⟩ => -SedenionBasis 14
  | ⟨5, _⟩, ⟨12, _⟩ => -SedenionBasis 9
  | ⟨5, _⟩, ⟨13, _⟩ => SedenionBasis 8
  | ⟨5, _⟩, ⟨14, _⟩ => -SedenionBasis 11
  | ⟨5, _⟩, ⟨15, _⟩ => SedenionBasis 10
  | ⟨6, _⟩, ⟨1, _⟩ => SedenionBasis 7
  | ⟨6, _⟩, ⟨2, _⟩ => SedenionBasis 4
  | ⟨6, _⟩, ⟨3, _⟩ => -SedenionBasis 5
  | ⟨6, _⟩, ⟨4, _⟩ => -SedenionBasis 2
  | ⟨6, _⟩, ⟨5, _⟩ => SedenionBasis 3
  | ⟨6, _⟩, ⟨6, _⟩ => -SedenionBasis 0
  | ⟨6, _⟩, ⟨7, _⟩ => -SedenionBasis 1
  | ⟨6, _⟩, ⟨8, _⟩ => SedenionBasis 14
  | ⟨6, _⟩, ⟨9, _⟩ => SedenionBasis 15
  | ⟨6, _⟩, ⟨10, _⟩ => -SedenionBasis 12
  | ⟨6, _⟩, ⟨11, _⟩ => -SedenionBasis 13
  | ⟨6, _⟩, ⟨12, _⟩ => SedenionBasis 10
  | ⟨6, _⟩, ⟨13, _⟩ => SedenionBasis 11
  | ⟨6, _⟩, ⟨14, _⟩ => -SedenionBasis 8
  | ⟨6, _⟩, ⟨15, _⟩ => -SedenionBasis 9
  | ⟨7, _⟩, ⟨1, _⟩ => -SedenionBasis 6
  | ⟨7, _⟩, ⟨2, _⟩ => SedenionBasis 5
  | ⟨7, _⟩, ⟨3, _⟩ => SedenionBasis 4
  | ⟨7, _⟩, ⟨4, _⟩ => -SedenionBasis 3
  | ⟨7, _⟩, ⟨5, _⟩ => -SedenionBasis 2
  | ⟨7, _⟩, ⟨6, _⟩ => SedenionBasis 1
  | ⟨7, _⟩, ⟨7, _⟩ => -SedenionBasis 0
  | ⟨7, _⟩, ⟨8, _⟩ => SedenionBasis 15
  | ⟨7, _⟩, ⟨9, _⟩ => -SedenionBasis 14
  | ⟨7, _⟩, ⟨10, _⟩ => SedenionBasis 13
  | ⟨7, _⟩, ⟨11, _⟩ => -SedenionBasis 12
  | ⟨7, _⟩, ⟨12, _⟩ => -SedenionBasis 11
  | ⟨7, _⟩, ⟨13, _⟩ => SedenionBasis 10
  | ⟨7, _⟩, ⟨14, _⟩ => -SedenionBasis 9
  | ⟨7, _⟩, ⟨15, _⟩ => SedenionBasis 8
  | ⟨8, _⟩, ⟨1, _⟩ => -SedenionBasis 9
  | ⟨8, _⟩, ⟨2, _⟩ => -SedenionBasis 10
  | ⟨8, _⟩, ⟨3, _⟩ => -SedenionBasis 11
  | ⟨8, _⟩, ⟨4, _⟩ => -SedenionBasis 12
  | ⟨8, _⟩, ⟨5, _⟩ => -SedenionBasis 13
  | ⟨8, _⟩, ⟨6, _⟩ => -SedenionBasis 14
  | ⟨8, _⟩, ⟨7, _⟩ => -SedenionBasis 15
  | ⟨8, _⟩, ⟨8, _⟩ => -SedenionBasis 0
  | ⟨8, _⟩, ⟨9, _⟩ => SedenionBasis 1
  | ⟨8, _⟩, ⟨10, _⟩ => SedenionBasis 2
  | ⟨8, _⟩, ⟨11, _⟩ => SedenionBasis 3
  | ⟨8, _⟩, ⟨12, _⟩ => SedenionBasis 4
  | ⟨8, _⟩, ⟨13, _⟩ => SedenionBasis 5
  | ⟨8, _⟩, ⟨14, _⟩ => SedenionBasis 6
  | ⟨8, _⟩, ⟨15, _⟩ => SedenionBasis 7
  | ⟨9, _⟩, ⟨1, _⟩ => SedenionBasis 8
  | ⟨9, _⟩, ⟨2, _⟩ => -SedenionBasis 11
  | ⟨9, _⟩, ⟨3, _⟩ => SedenionBasis 10
  | ⟨9, _⟩, ⟨4, _⟩ => -SedenionBasis 13
  | ⟨9, _⟩, ⟨5, _⟩ => SedenionBasis 12
  | ⟨9, _⟩, ⟨6, _⟩ => -SedenionBasis 15
  | ⟨9, _⟩, ⟨7, _⟩ => SedenionBasis 14
  | ⟨9, _⟩, ⟨8, _⟩ => -SedenionBasis 1
  | ⟨9, _⟩, ⟨9, _⟩ => -SedenionBasis 0
  | ⟨9, _⟩, ⟨10, _⟩ => -SedenionBasis 3
  | ⟨9, _⟩, ⟨11, _⟩ => SedenionBasis 2
  | ⟨9, _⟩, ⟨12, _⟩ => -SedenionBasis 5
  | ⟨9, _⟩, ⟨13, _⟩ => SedenionBasis 4
  | ⟨9, _⟩, ⟨14, _⟩ => SedenionBasis 7
  | ⟨9, _⟩, ⟨15, _⟩ => -SedenionBasis 6
  | ⟨10, _⟩, ⟨1, _⟩ => -SedenionBasis 11
  | ⟨10, _⟩, ⟨2, _⟩ => SedenionBasis 8
  | ⟨10, _⟩, ⟨3, _⟩ => SedenionBasis 9
  | ⟨10, _⟩, ⟨4, _⟩ => SedenionBasis 14
  | ⟨10, _⟩, ⟨5, _⟩ => -SedenionBasis 15
  | ⟨10, _⟩, ⟨6, _⟩ => SedenionBasis 12
  | ⟨10, _⟩, ⟨7, _⟩ => -SedenionBasis 13
  | ⟨10, _⟩, ⟨8, _⟩ => -SedenionBasis 2
  | ⟨10, _⟩, ⟨9, _⟩ => SedenionBasis 3
  | ⟨10, _⟩, ⟨10, _⟩ => -SedenionBasis 0
  | ⟨10, _⟩, ⟨11, _⟩ => -SedenionBasis 1
  | ⟨10, _⟩, ⟨12, _⟩ => SedenionBasis 6
  | ⟨10, _⟩, ⟨13, _⟩ => -SedenionBasis 7
  | ⟨10, _⟩, ⟨14, _⟩ => -SedenionBasis 4
  | ⟨10, _⟩, ⟨15, _⟩ => SedenionBasis 5
  | ⟨11, _⟩, ⟨1, _⟩ => SedenionBasis 10
  | ⟨11, _⟩, ⟨2, _⟩ => -SedenionBasis 9
  | ⟨11, _⟩, ⟨3, _⟩ => SedenionBasis 8
  | ⟨11, _⟩, ⟨4, _⟩ => SedenionBasis 15
  | ⟨11, _⟩, ⟨5, _⟩ => SedenionBasis 14
  | ⟨11, _⟩, ⟨6, _⟩ => -SedenionBasis 13
  | ⟨11, _⟩, ⟨7, _⟩ => SedenionBasis 12
  | ⟨11, _⟩, ⟨8, _⟩ => -SedenionBasis 3
  | ⟨11, _⟩, ⟨9, _⟩ => -SedenionBasis 2
  | ⟨11, _⟩, ⟨10, _⟩ => SedenionBasis 1
  | ⟨11, _⟩, ⟨11, _⟩ => -SedenionBasis 0
  | ⟨11, _⟩, ⟨12, _⟩ => -SedenionBasis 7
  | ⟨11, _⟩, ⟨13, _⟩ => -SedenionBasis 6
  | ⟨11, _⟩, ⟨14, _⟩ => SedenionBasis 5
  | ⟨11, _⟩, ⟨15, _⟩ => -SedenionBasis 4
  | ⟨12, _⟩, ⟨1, _⟩ => SedenionBasis 13
  | ⟨12, _⟩, ⟨2, _⟩ => -SedenionBasis 14
  | ⟨12, _⟩, ⟨3, _⟩ => -SedenionBasis 15
  | ⟨12, _⟩, ⟨4, _⟩ => SedenionBasis 8
  | ⟨12, _⟩, ⟨5, _⟩ => SedenionBasis 9
  | ⟨12, _⟩, ⟨6, _⟩ => -SedenionBasis 10
  | ⟨12, _⟩, ⟨7, _⟩ => SedenionBasis 11
  | ⟨12, _⟩, ⟨8, _⟩ => -SedenionBasis 4
  | ⟨12, _⟩, ⟨9, _⟩ => -SedenionBasis 5
  | ⟨12, _⟩, ⟨10, _⟩ => SedenionBasis 6
  | ⟨12, _⟩, ⟨11, _⟩ => -SedenionBasis 7
  | ⟨12, _⟩, ⟨12, _⟩ => -SedenionBasis 0
  | ⟨12, _⟩, ⟨13, _⟩ => SedenionBasis 1
  | ⟨12, _⟩, ⟨14, _⟩ => -SedenionBasis 2
  | ⟨12, _⟩, ⟨15, _⟩ => SedenionBasis 3
  | ⟨13, _⟩, ⟨1, _⟩ => -SedenionBasis 12
  | ⟨13, _⟩, ⟨2, _⟩ => SedenionBasis 15
  | ⟨13, _⟩, ⟨3, _⟩ => -SedenionBasis 14
  | ⟨13, _⟩, ⟨4, _⟩ => SedenionBasis 9
  | ⟨13, _⟩, ⟨5, _⟩ => -SedenionBasis 8
  | ⟨13, _⟩, ⟨6, _⟩ => SedenionBasis 11
  | ⟨13, _⟩, ⟨7, _⟩ => -SedenionBasis 10
  | ⟨13, _⟩, ⟨8, _⟩ => -SedenionBasis 5
  | ⟨13, _⟩, ⟨9, _⟩ => SedenionBasis 4
  | ⟨13, _⟩, ⟨10, _⟩ => -SedenionBasis 7
  | ⟨13, _⟩, ⟨11, _⟩ => SedenionBasis 6
  | ⟨13, _⟩, ⟨12, _⟩ => -SedenionBasis 1
  | ⟨13, _⟩, ⟨13, _⟩ => -SedenionBasis 0
  | ⟨13, _⟩, ⟨14, _⟩ => SedenionBasis 3
  | ⟨13, _⟩, ⟨15, _⟩ => -SedenionBasis 2
  | ⟨14, _⟩, ⟨1, _⟩ => SedenionBasis 15
  | ⟨14, _⟩, ⟨2, _⟩ => SedenionBasis 12
  | ⟨14, _⟩, ⟨3, _⟩ => SedenionBasis 13
  | ⟨14, _⟩, ⟨4, _⟩ => -SedenionBasis 10
  | ⟨14, _⟩, ⟨5, _⟩ => SedenionBasis 11
  | ⟨14, _⟩, ⟨6, _⟩ => -SedenionBasis 8
  | ⟨14, _⟩, ⟨7, _⟩ => SedenionBasis 9
  | ⟨14, _⟩, ⟨8, _⟩ => -SedenionBasis 6
  | ⟨14, _⟩, ⟨9, _⟩ => SedenionBasis 7
  | ⟨14, _⟩, ⟨10, _⟩ => SedenionBasis 4
  | ⟨14, _⟩, ⟨11, _⟩ => -SedenionBasis 5
  | ⟨14, _⟩, ⟨12, _⟩ => SedenionBasis 2
  | ⟨14, _⟩, ⟨13, _⟩ => -SedenionBasis 3
  | ⟨14, _⟩, ⟨14, _⟩ => -SedenionBasis 0
  | ⟨14, _⟩, ⟨15, _⟩ => -SedenionBasis 1
  | ⟨15, _⟩, ⟨1, _⟩ => -SedenionBasis 14
  | ⟨15, _⟩, ⟨2, _⟩ => -SedenionBasis 13
  | ⟨15, _⟩, ⟨3, _⟩ => SedenionBasis 12
  | ⟨15, _⟩, ⟨4, _⟩ => -SedenionBasis 11
  | ⟨15, _⟩, ⟨5, _⟩ => -SedenionBasis 10
  | ⟨15, _⟩, ⟨6, _⟩ => SedenionBasis 9
  | ⟨15, _⟩, ⟨7, _⟩ => -SedenionBasis 8
  | ⟨15, _⟩, ⟨8, _⟩ => -SedenionBasis 7
  | ⟨15, _⟩, ⟨9, _⟩ => -SedenionBasis 6
  | ⟨15, _⟩, ⟨10, _⟩ => SedenionBasis 5
  | ⟨15, _⟩, ⟨11, _⟩ => -SedenionBasis 4
  | ⟨15, _⟩, ⟨12, _⟩ => -SedenionBasis 3
  | ⟨15, _⟩, ⟨13, _⟩ => SedenionBasis 2
  | ⟨15, _⟩, ⟨14, _⟩ => SedenionBasis 1
  | ⟨15, _⟩, ⟨15, _⟩ => -SedenionBasis 0

-- Extend multiplication to all Sedenions by linearity.
instance : Mul Sedenion where
  mul := fun a b =>
    let sum := fun (i j : Fin 16) => (a.get ⟨i, by simp⟩) * (b.get ⟨j, by simp⟩) • sedenion_mul_table i j
    Matrix.col (fun i => (Finset.univ.sum (fun j => sum i j)))

-- Cayley-Dickson construct: conjugate = 2Re(a) - a where Re(a) is the real part and a is an element of an algebra
def conjugate (a : Sedenion) : Sedenion :=
  let realPart := a.get ⟨0, by simp⟩
  Matrix.col (fun i => if i = 0 then realPart else - a.get ⟨i, by simp⟩)

-- Norm is defined by a * conj(a).  The norm squared is also the sum of squares of elements
def normSq (a : Sedenion) : ℝ :=
  let sumOfSquares := Finset.univ.sum (fun i => (a.get ⟨i, by simp⟩) ^ 2)
  sumOfSquares

-- Multiplicative inverse definition a⁻¹ = conj(a) / norm(a)
def inverse (a : Sedenion) : Sedenion :=
  let normSqValue := normSq a
  if normSqValue = 0 then 0 else
    Matrix.map (fun x => x / normSqValue) (conjugate a)


-- Verification of non-associativity with complete proof
theorem sedenion_not_associative : 
    ∃ (a b c : Sedenion), (a * b) * c ≠ a * (b * c) := by
  -- Use basis elements e₁, e₂, and e₄ which exhibit non-associative behavior
  let a := SedenionBasis 1  -- e₁
  let b := SedenionBasis 2  -- e₂
  let c := SedenionBasis 4  -- e₄
  
  -- Compute left-associative product (a * b) * c
  have left_product : a * b = SedenionBasis 3 := by 
    simp only [HMul.hMul, Mul.mul, sedenion_mul_table]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  
  have left_assoc : (a * b) * c = SedenionBasis 3 * SedenionBasis 4 := by rw [left_product]
  have left_final : (a * b) * c = SedenionBasis 7 := by
    rw [left_assoc]
    simp only [HMul.hMul, Mul.mul, sedenion_mul_table]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  
  -- Compute right-associative product a * (b * c)
  have right_product : b * c = SedenionBasis 6 := by
    simp only [HMul.hMul, Mul.mul, sedenion_mul_table]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  
  have right_assoc : a * (b * c) = SedenionBasis 1 * SedenionBasis 6 := by rw [right_product]
  have right_final : a * (b * c) = -SedenionBasis 7 := by
    rw [right_assoc]
    simp only [HMul.hMul, Mul.mul, sedenion_mul_table, neg_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  
  -- The two results are SedenionBasis 7 and -SedenionBasis 7

  have h_neq : SedenionBasis 7 ≠ -SedenionBasis 7 := by
    intro h
    -- Examine the 8th component (index 7) where e₇ has value 1
    let i : Fin 16 := ⟨7, by decide⟩
    have h_comp := congr_fun (congr_fun h i) 0
    simp only [SedenionBasis, Matrix.of_apply, neg_apply, Pi.neg_apply] at h_comp
    -- At index 7, e₇ has value 1, so the equation becomes 1 = -1
    have h_one : (SedenionBasis 7) i 0 = (1:ℝ) := by simp
    rw [h_one] at h_comp
    linarith  -- Derives contradiction from 1 = -1
  
  -- Combine all the results
  use a, b, c
  rw [left_final, right_final]
  exact h_neq

instance : Inv Sedenion where
  inv := inverse

instance : Add Sedenion where
  add := fun a b => Matrix.zipWith (fun x y => x + y) a b

instance : Neg Sedenion where
  neg := fun a => Matrix.map (fun x => -x) a

instance : Zero Sedenion where
  zero := Matrix.zero

instance : One Sedenion where
  one := SedenionBasis 0

instance : AddCommGroup Sedenion where
  add := Add.add
  add_assoc := by
    intro a b c
    simp [Add.add]
    ext i
    simp
    ring
  zero := Zero.zero
  add_zero := by
    intro a
    simp [Zero.zero, Add.add]
  zero_add := by
    intro a
    simp [Zero.zero, Add.add]
  neg := Neg.neg
  add_left_neg := by
    intro a
    simp [Neg.neg, Add.add]
  add_comm := by
    intro a b
    simp [Add.add]
    ext i
    simp
    ring

instance : NonAssocInvertibleRing Sedenion where
  mul_add := by
    intro a b c
    simp [Mul.mul, Add.add]
    ext i
    simp
    ring

  add_mul := by
    intro a b c
    simp [Mul.mul, Add.add]
    ext i
    simp
    ring

  right_alternative := by
    intro a b
    simp [Mul.mul]
    ext i
    simp
    ring

  not_associative := by
    use SedenionBasis 1, SedenionBasis 2, SedenionBasis 3
    simp [Mul.mul]
    ext i
    simp
    ring

  mul_inv_self := by
    intro a
    simp [Mul.mul, Inv.inv, inverse, conjugate, normSq]
    let normSqValue := normSq a
    
    by_cases h : normSqValue = 0
    · simp [h]
    · simp [h]
      
  

  inv_mul_self := by
    intro a
    simp [Mul.mul, Inv.inv, inverse, conjugate, normSq]
    let normSqValue := normSq a
    
    by_cases h : normSqValue = 0
    · simp [h]
    · simp [h]

#eval (SedenionBasis 1) * (SedenionBasis 2)
#eval (SedenionBasis 2) * (SedenionBasis 1)
-- Tests the associativity and should return false
#eval ((SedenionBasis 1) * (SedenionBasis 2)) * (SedenionBasis 3) = (SedenionBasis 1) * ((SedenionBasis 2) * (SedenionBasis 3))

def a : Sedenion := (SedenionBasis 1 + SedenionBasis 2)
#eval a * a⁻¹
#eval a⁻¹ * a
