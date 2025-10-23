import Mathlib.Data.Real.Basic
import Mathlib.Algebra.GroupPower.Basic

-- Define quaternions
structure Quaternion where
  re : ℝ
  i : ℝ
  j : ℝ
  k : ℝ

-- Quaternion multiplication
def Quaternion.mul (q1 q2 : Quaternion) : Quaternion :=
  { re := q1.re * q2.re - q1.i * q2.i - q1.j * q2.j - q1.k * q2.k,
    i := q1.re * q2.i + q1.i * q2.re + q1.j * q2.k - q1.k * q2.j,
    j := q1.re * q2.j - q1.i * q2.k + q1.j * q2.re + q1.k * q2.i,
    k := q1.re * q2.k + q1.i * q2.j - q1.j * q2.i + q1.k * q2.re }

-- Quaternion inversion
def Quaternion.inv (q : Quaternion) : Quaternion :=
  let normSq := q.re^2 + q.i^2 + q.j^2 + q.k^2
  { re := q.re / normSq,
    i := -q.i / normSq,
    j := -q.j / normSq,
    k := -q.k / normSq }

-- Define the custom operation `circ`
def Quaternion.circ (a b : Quaternion) : Quaternion :=
  Quaternion.mul (Quaternion.inv b) a

-- Now we want to prove or disprove `a ∘ b = b⁻¹ ∘ a`
theorem quaternion_circ_eq (a b : Quaternion) : Quaternion.circ a b = Quaternion.circ (Quaternion.inv b) a :=
  by
    -- Expand both sides using definitions
    simp [Quaternion.circ, Quaternion.inv, Quaternion.mul]
    -- Note: the proof will be non-trivial and likely involves showing that
    -- (Quaternion.inv b * a) = (a.inv * Quaternion.inv b)
    -- This will not generally hold due to non-commutativity

end
