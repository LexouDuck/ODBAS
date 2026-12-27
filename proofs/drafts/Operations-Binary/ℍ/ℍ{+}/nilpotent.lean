import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basic

structure Quaternion where
  w x y z : ℝ

def Quaternion.add (a b : Quaternion) : Quaternion :=
  { w := a.w + b.w,
    x := a.x + b.x,
    y := a.y + b.y,
    z := a.z + b.z }

def scalarMult2 (a : Quaternion) : Quaternion :=
  { w := 2 * a.w,
    x := 2 * a.x,
    y := 2 * a.y,
    z := 2 * a.z }

-- Prove that if 2a = 2b, then a = b
theorem doubleEqImpliesEq (a b : Quaternion) : scalarMult2 a = scalarMult2 b → a = b :=
begin
  intro h,
  -- Unpack the definitions of scalarMult2
  cases a with aw ax ay az,
  cases b with bw bx by bz,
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
