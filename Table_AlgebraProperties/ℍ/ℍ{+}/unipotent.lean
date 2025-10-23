import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basic

structure Quaternion where
  w x y z : ℝ

instance : Add Quaternion where
  add q1 q2 := ⟨ q1.w + q2.w, q1.x + q2.x, q1.y + q2.y, q1.z + q2.z ⟩

def scalarMult2 (q : Quaternion) : Quaternion :=
  ⟨ 2 * q.w, 2 * q.x, 2 * q.y, 2 * q.z ⟩

-- Prove that if 2a = 2b, then a = b
theorem doubleEqImpliesEq (a b : Quaternion) : scalarMult2 a = scalarMult2 b → a = b :=
begin
  intro h,
  -- Unpack the definitions of scalarMult2
  cases a with aw ax ay az,
  cases b with bw bx by bz,
  -- Simplify using the definition of scalarMult2
  simp [scalarMult2] at h,
  -- Prove equality of each component
  have h_w : 2 * aw = 2 * bw, from h.w,
  have h_x : 2 * ax = 2 * bx, from h.x,
  have h_y : 2 * ay = 2 * by, from h.y,
  have h_z : 2 * az = 2 * bz, from h.z,
  -- Simplify to show aw = bw, ax = bx, ay = by, az = bz
  have eq_w : aw = bw, from mul_eq_mul_iff_eq.mp h_w,
  have eq_x : ax = bx, from mul_eq_mul_iff_eq.mp h_x,
  have eq_y : ay = by, from mul_eq_mul_iff_eq.mp h_y,
  have eq_z : az = bz, from mul_eq_mul_iff_eq.mp h_z,
  -- Construct the result
  exact ⟨ eq_w, eq_x, eq_y, eq_z ⟩,
end
