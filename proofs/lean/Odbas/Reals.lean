import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.NormNum

/-! Functions on ℝ that Mathlib has no name for. -/

namespace Odbas.Reals

/-- ³√x. A power of a negative number is something else in Mathlib. -/
noncomputable def cbrt (x : ℝ) : ℝ := if 0 ≤ x then x ^ (1 / 3 : ℝ) else -(-x) ^ (1 / 3 : ℝ)
/-- The angle between 0 and π with the given cotangent. -/
noncomputable def arccot (x : ℝ) : ℝ := Real.pi / 2 - Real.arctan x
/-- The area under the bell curve between −x and x, scaled to go from −1 to 1. -/
noncomputable def erf (x : ℝ) : ℝ := 2 / √Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)

/-! ### ³√x -/

theorem cbrt_neg (x : ℝ) : cbrt (-x) = -cbrt x := by
  unfold cbrt
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), neg_neg]
  · simp
  · rw [ite_eq_right (by linarith), ite_eq_left h.le, neg_neg]
theorem cube_cbrt (x : ℝ) : cbrt x ^ 3 = x := by
  have pos {y : ℝ} (h : 0 ≤ y) : cbrt y ^ 3 = y := by
    rw [cbrt, ite_eq_left h, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
  rcases le_total 0 x with h | h
  · exact pos h
  · have := pos (neg_nonneg.mpr h); rw [cbrt_neg] at this; nlinarith [this]
theorem cube_strictMono : StrictMono fun x : ℝ => x ^ 3 := (by decide : Odd 3).strictMono_pow
theorem cbrt_eq {x y : ℝ} (h : y ^ 3 = x) : cbrt x = y :=
  cube_strictMono.injective ((cube_cbrt x).trans h.symm)
theorem cbrt_strictMono : StrictMono cbrt := fun x y h => by
  have : cbrt x ^ 3 < cbrt y ^ 3 := by rwa [cube_cbrt, cube_cbrt]
  exact cube_strictMono.lt_iff_lt.mp this
theorem cbrt_contDiffAt {n : WithTop ℕ∞} {x : ℝ} (h : x ≠ 0) : ContDiffAt ℝ n cbrt x := by
  have pos {y : ℝ} (h : 0 < y) : ContDiffAt ℝ n cbrt y :=
    (Real.contDiffAt_rpow_const_of_ne h.ne').congr_of_eventuallyEq <|
      (eventually_gt_nhds h).mono fun z hz => by rw [cbrt, ite_eq_left (le_of_lt hz)]
  rcases h.lt_or_gt with h | h
  · have := ((pos (neg_pos.mpr h)).comp x contDiffAt_id.neg).neg
    refine this.congr_of_eventuallyEq (.of_forall fun z => ?_)
    simp [cbrt_neg]
  · exact pos h
theorem cbrt_continuous : Continuous cbrt := by
  have s : Function.Surjective fun x : ℝ => x ^ 3 := fun x => ⟨cbrt x, cube_cbrt x⟩
  have : cbrt = (cube_strictMono.orderIsoOfSurjective _ s).symm := funext fun x => cbrt_eq (by
    exact (cube_strictMono.orderIsoOfSurjective _ s).apply_symm_apply x)
  rw [this]; exact OrderIso.continuous _

/-! ### erf -/

theorem erf_zero : erf 0 = 0 := by simp [erf]
theorem bell_continuous : Continuous fun t : ℝ => Real.exp (-t ^ 2) := by fun_prop
theorem scale_pos : 0 < 2 / √Real.pi := by positivity
theorem erf_hasDerivAt (x : ℝ) : HasDerivAt erf (2 / √Real.pi * Real.exp (-x ^ 2)) x :=
  (intervalIntegral.integral_hasDerivAt_right (bell_continuous.intervalIntegrable _ _)
    (bell_continuous.stronglyMeasurableAtFilter _ _) bell_continuous.continuousAt).const_mul _
theorem erf_strictMono : StrictMono erf := strictMono_of_deriv_pos fun x => by
  rw [(erf_hasDerivAt x).deriv]; have := scale_pos; positivity
theorem erf_neg (x : ℝ) : erf (-x) = -erf x := by
  have : ∫ t in (0 : ℝ)..-x, Real.exp (-t ^ 2) = -∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) := by
    rw [intervalIntegral.integral_symm, neg_inj]
    have := intervalIntegral.integral_comp_neg (a := 0) (b := x) fun t => Real.exp (-t ^ 2)
    simpa using this.symm
  rw [erf, erf, this, mul_neg]
/-- The bell curve is below 1 / (1 + t²), so that its area is less than that of the latter. It is
enough to know that erf stays below some number. -/
theorem erf_lt (x : ℝ) : erf x < 3 := by
  rcases le_total x 0 with h | h
  · exact ((erf_strictMono.monotone h).trans_eq erf_zero).trans_lt three_pos
  have inverse : Continuous fun t : ℝ => (1 + t ^ 2)⁻¹ :=
    Continuous.inv₀ (continuous_const.add (continuous_pow 2)) fun t => (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
  have area : ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) ≤ ∫ t in (0 : ℝ)..x, (1 + t ^ 2)⁻¹ :=
    intervalIntegral.integral_mono_on h (bell_continuous.intervalIntegrable _ _)
      (inverse.intervalIntegrable _ _) fun t _ => by
        rw [Real.exp_neg]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (t ^ 2)])
  rw [integral_inv_one_add_sq, Real.arctan_zero, sub_zero] at area
  have s := Real.sq_sqrt Real.pi_pos.le
  have p : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have q : √Real.pi < 3 := by nlinarith [Real.pi_le_four]
  calc erf x ≤ 2 / √Real.pi * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left (area.trans (Real.arctan_lt_pi_div_two x).le) scale_pos.le
    _ = √Real.pi := by field_simp; linarith
    _ < 3 := q
theorem erf_smooth : ContDiff ℝ (⊤ : ℕ∞) erf := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (erf_hasDerivAt x).differentiableAt, ?_⟩
  rw [show deriv erf = fun x => 2 / √Real.pi * Real.exp (-x ^ 2) from
    funext fun x => (erf_hasDerivAt x).deriv]
  fun_prop

end Odbas.Reals
