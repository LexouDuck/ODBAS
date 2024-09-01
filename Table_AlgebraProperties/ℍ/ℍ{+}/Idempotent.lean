import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Basic

structure Quaternion where
  re : ℝ
  i : ℝ
  j : ℝ
  k : ℝ

def quaternionMul (q1 q2 : Quaternion) : Quaternion :=
  { re := q1.re * q2.re - q1.i * q2.i - q1.j * q2.j - q1.k * q2.k,
    i  := q1.re * q2.i + q1.i * q2.re + q1.j * q2.k - q1.k * q2.j,
    j  := q1.re * q2.j - q1.i * q2.k + q1.j * q2.re + q1.k * q2.i,
    k  := q1.re * q2.k + q1.i * q2.j - q1.j * q2.i + q1.k * q2.re }

-- Show that quaternion multiplication is not idempotent
lemma quaternion_mul_self (q : Quaternion) : quaternionMul q q ≠ q :=
begin
  -- Case 1: q is the zero quaternion
  by_cases h : q = ⟨0, 0, 0, 0⟩,
  { simp [quaternionMul, h], -- Simplify using the fact that q is zero
    exact ⟨false.elim (h ▸ (by rfl)), rfl⟩ },
  
  -- Case 2: q is not the zero quaternion
  { -- Placeholder for a more detailed proof
    -- You would need to show that quaternionMul q q is not equal to q
    -- For non-zero quaternions
    sorry
  }
end

-- Define quaternion addition
def quaternionAdd (q1 q2 : Quaternion) : Quaternion :=
  { re := q1.re + q2.re,
    i  := q1.i + q2.i,
    j  := q1.j + q2.j,
    k  := q1.k + q2.k }

-- Show quaternion addition is idempotent only for zero
lemma quaternion_add_self (q : Quaternion) : quaternionAdd q q = q ↔ q = ⟨0, 0, 0, 0⟩ :=
begin
  split,
  { intro h,
    -- Show that if 2*q = q, then q must be zero
    ext,
    simp [quaternionAdd] at h,
    -- Solve the equations for each component
    have h_re : 2 * q.re = q.re, from h.re,
    have h_i : 2 * q.i = q.i, from h.i,
    have h_j : 2 * q.j = q.j, from h.j,
    have h_k : 2 * q.k = q.k, from h.k,
    -- Since 2 * x = x implies x = 0, solve for q being zero
    have eq_re : q.re = 0, from mul_eq_mul_iff_eq.mp h_re,
    have eq_i : q.i = 0, from mul_eq_mul_iff_eq.mp h_i,
    have eq_j : q.j = 0, from mul_eq_mul_iff_eq.mp h_j,
    have eq_k : q.k = 0, from mul_eq_mul_iff_eq.mp h_k,
    exact ⟨ eq_re, eq_i, eq_j, eq_k ⟩ },

  { intro h,
    -- Direct substitution when q is zero
    simp [quaternionAdd, h] }
end
