import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Odbas.Climbing

/-! What is needed of sinh, cosh and tanh, that Mathlib does not have. -/

namespace Odbas.Hyperbolic
open Real

theorem one_lt_sinh : 1 < sinh 1 := self_lt_sinh_iff.mpr one_pos
theorem one_lt_cosh_one : 1 < cosh 1 := one_lt_cosh.mpr one_ne_zero
theorem sinh_two : sinh 2 = 2 * sinh 1 * cosh 1 := by
  have := sinh_two_mul 1; rwa [mul_one] at this
/-- cosh is always above the diagonal. -/
theorem self_lt_cosh (x : ℝ) : x < cosh x := by
  rcases le_or_gt x 0 with h | h
  · exact h.trans_lt (cosh_pos x)
  · exact (self_lt_sinh_iff.mpr h).trans (sinh_lt_cosh x)

theorem tanh_eq (x : ℝ) : tanh x = sinh x / cosh x := tanh_eq_sinh_div_cosh x
theorem tanh_range (x : ℝ) : tanh x ∈ Set.Ioo (-1) 1 := tanh_bijOn.mapsTo (Set.mem_univ x)
theorem tanh_strictMono : StrictMono tanh := fun x y h => by
  by_contra k
  have := artanh_le_artanh (tanh_range y).1 (tanh_range x).2 (not_lt.mp k)
  rw [artanh_tanh, artanh_tanh] at this; linarith
theorem tanh_pos : 0 < tanh 1 := by have := tanh_strictMono one_pos; rwa [tanh_zero] at this
theorem tanh_two : tanh 2 < 2 * tanh 1 := by
  have c := cosh_pos 1
  have s : 0 < sinh 1 := by linarith [one_lt_sinh]
  have d : cosh 2 = 2 * cosh 1 ^ 2 - 1 := by
    rw [show (2 : ℝ) = 2 * 1 by norm_num, cosh_two_mul, sinh_sq]; ring
  have c2 := cosh_pos 2
  rw [tanh_eq, tanh_eq, sinh_two, mul_div_assoc', div_lt_div_iff₀ c2 c, d]
  nlinarith [one_lt_cosh_one, mul_pos s c]
theorem tanh_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n tanh := by
  have : tanh = fun x => sinh x / cosh x := funext tanh_eq
  rw [this]; exact contDiff_sinh.div contDiff_cosh fun x => (cosh_pos x).ne'
/-- tanh is under the diagonal on the right of 0, since x − tanh(x) has the slope tanh²(x). -/
theorem tanh_ne {x : ℝ} (h : x ≠ 0) : tanh x ≠ x := by
  have d (x : ℝ) : HasDerivAt (fun x => x * cosh x - sinh x) (x * sinh x) x := by
    have := ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)
    convert this using 1; ring
  have m : StrictMonoOn (fun x => x * cosh x - sinh x) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x _ => (d x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    rw [(d x).deriv]; exact mul_pos hx (sinh_pos_iff.mpr hx)
  have pos {x : ℝ} (h : 0 < x) : tanh x < x := by
    have := m Set.self_mem_Ici h.le h
    simp only [zero_mul, sinh_zero, sub_zero] at this
    rw [tanh_eq, div_lt_iff₀ (cosh_pos x)]; linarith
  rcases lt_or_gt_of_ne h with l | l
  · have := pos (neg_pos.mpr l); rw [tanh_neg] at this; linarith [this]
  · exact (pos l).ne

theorem artanh_contDiffAt {x : ℝ} (h : x ∈ Set.Ioo (-1) 1) {n : WithTop ℕ∞} : ContDiffAt ℝ n artanh x := by
  have p : 0 < 1 + x := by linarith [h.1]
  have q : 0 < 1 - x := by linarith [h.2]
  have r : 0 < (1 + x) / (1 - x) := div_pos p q
  have d : ContDiffAt ℝ n (fun x : ℝ => (1 + x) / (1 - x)) x :=
    (contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id) q.ne'
  exact ContDiffAt.log (d.sqrt r.ne') (sqrt_pos.mpr r).ne'

end Odbas.Hyperbolic
