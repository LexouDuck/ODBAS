import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Basic

-- Define the quaternion structure
structure Quaternion where
  re : ℝ   -- real part
  i : ℝ    -- coefficient of i
  j : ℝ    -- coefficient of j
  k : ℝ    -- coefficient of k

namespace Quaternion

-- Define quaternion addition
def add (q1 q2 : Quaternion) : Quaternion :=
{ re := q1.re + q2.re,
  i := q1.i + q2.i,
  j := q1.j + q2.j,
  k := q1.k + q2.k }

-- Define quaternion multiplication
def mul (q1 q2 : Quaternion) : Quaternion :=
{ re := q1.re * q2.re - q1.i * q2.i - q1.j * q2.j - q1.k * q2.k,
  i := q1.re * q2.i + q1.i * q2.re + q1.j * q2.k - q1.k * q2.j,
  j := q1.re * q2.j - q1.i * q2.k + q1.j * q2.re + q1.k * q2.i,
  k := q1.re * q2.k + q1.i * q2.j - q1.j * q2.i + q1.k * q2.re }

-- Define quaternion notation for addition and multiplication
infixl:70 " ⊕ " := add
infixl:70 " ⊗ " := mul

-- Example quaternions
def q1 : Quaternion := ⟨1, 2, 3, 4⟩
def q2 : Quaternion := ⟨5, 6, 7, 8⟩

-- Calculate q1 ⊕ q2 and q1 ⊗ q2
def sum : Quaternion := q1 ⊕ q2
def product : Quaternion := q1 ⊗ q2

end Quaternion
