import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Odbas.Towers

/-! Each quaternion of length 1 is `r × v × r⁻¹ × v⁻¹` for two others: `r` is a square root of it, and `v` turns
`r` into its inverse. So the group of quaternions is not solvable. -/

namespace Odbas.UnitQuaternions
open Quaternion

theorem square_root (q : ℍ[ℝ]) (h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1) (n : q.re ≠ -1) :
    ∃ r : ℍ[ℝ], r.re ^ 2 + r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2 = 1 ∧ r * r = q := by
  have p : 0 < 2 * (1 + q.re) := by
    have : -1 ≤ q.re := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK, sq_nonneg (q.re - 1)]
    have := lt_of_le_of_ne this n.symm; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(2 * (1 + q.re)) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 2 * (1 + q.re) := by rw [hs]; exact Real.sq_sqrt p.le
  have s0 : s ≠ 0 := fun e => by rw [e] at hs2; linarith
  refine ⟨⟨(1 + q.re) / s, q.imI / s, q.imJ / s, q.imK / s⟩, ?_, ?_⟩
  · simp only [div_pow]; rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 s0), hs2]; linear_combination h
  · ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> field_simp <;> rw [hs2]
    · linear_combination -h
    all_goals ring
theorem turns (r : ℍ[ℝ]) : ∃ v : ℍ[ℝ], v.re ^ 2 + v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 = 1 ∧ v * r = star r * v := by
  by_cases h : r.imI ^ 2 + r.imJ ^ 2 = 0
  · have hi : r.imI = 0 := by nlinarith [sq_nonneg r.imI, sq_nonneg r.imJ]
    have hj : r.imJ = 0 := by nlinarith [sq_nonneg r.imI, sq_nonneg r.imJ]
    exact ⟨⟨0, 1, 0, 0⟩, by norm_num, by ext <;> simp [hi, hj]⟩
  · have p : 0 < r.imI ^ 2 + r.imJ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(r.imI ^ 2 + r.imJ ^ 2) := ⟨_, rfl⟩
    have hs2 : s ^ 2 = r.imI ^ 2 + r.imJ ^ 2 := by rw [hs]; exact Real.sq_sqrt p.le
    have s0 : s ≠ 0 := fun e => by rw [e] at hs2; linarith
    refine ⟨⟨0, -r.imJ / s, r.imI / s, 0⟩, ?_, ?_⟩
    · simp only [div_pow]; field_simp; rw [hs2]; ring
    · ext <;> simp <;> ring
private theorem ne {r : ℍ[ℝ]} (h : r.re ^ 2 + r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2 = 1) : r ≠ 0 := fun e => by rw [e] at h; simp at h
theorem not_solvable : ¬ Binary.Solvable ((· * ·) : ℍ[ℝ]ˣ → ℍ[ℝ]ˣ → ℍ[ℝ]ˣ) :=
  Towers.not_solvable_perfect (K := fun q => q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2 = 1) (fun c hc => by
    have key : ∃ r v : ℍ[ℝ], r.re ^ 2 + r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2 = 1 ∧ v.re ^ 2 + v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 = 1 ∧
        r * v = c * (v * r) := by
      by_cases n : c.1.re = -1
      · rw [n] at hc
        have hi : c.1.imI = 0 := by nlinarith [sq_nonneg c.1.imI, sq_nonneg c.1.imJ, sq_nonneg c.1.imK]
        have hj : c.1.imJ = 0 := by nlinarith [sq_nonneg c.1.imI, sq_nonneg c.1.imJ, sq_nonneg c.1.imK]
        have hk : c.1.imK = 0 := by nlinarith [sq_nonneg c.1.imI, sq_nonneg c.1.imJ, sq_nonneg c.1.imK]
        exact ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, by norm_num, by norm_num, by ext <;> simp [n, hi, hj, hk]⟩
      · obtain ⟨r, hr, e⟩ := square_root c.1 hc n
        obtain ⟨v, hv, t⟩ := turns r
        have one : r * star r = 1 := by rw [Quaternion.self_mul_star, Quaternion.normSq_def', hr]; rfl
        exact ⟨r, v, hr, hv, by rw [t, ← e, mul_assoc, ← mul_assoc r (star r), one, one_mul]⟩
    obtain ⟨r, v, hr, hv, e⟩ := key
    exact ⟨Units.mk0 r (ne hr), Units.mk0 v (ne hv), hr, hv, Units.ext e⟩)
    (c := -1) (by simp) (fun h => by have := congrArg (fun q : ℍ[ℝ]ˣ => q.1.re) h; norm_num at this)

end Odbas.UnitQuaternions
