import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A function that is as smooth as one wants, and whose derivatives at 0 are all 0. -/

namespace Odbas

/-- e^(−1/x²), and 0 at 0. -/
noncomputable def flat (x : ℝ) : ℝ := if x = 0 then 0 else Real.exp (-1 / x ^ 2)

namespace Flat
theorem zero : flat 0 = 0 := ite_eq_left rfl
theorem ne {x : ℝ} (h : x ≠ 0) : flat x = Real.exp (-1 / x ^ 2) := ite_eq_right h
theorem pos {x : ℝ} (h : x ≠ 0) : 0 < flat x := by rw [ne h]; exact Real.exp_pos _
theorem nonneg (x : ℝ) : 0 ≤ flat x := by
  rcases eq_or_ne x 0 with rfl | h
  · exact zero.ge
  · exact (pos h).le
theorem neg (x : ℝ) : flat (-x) = flat x := by simp only [flat, neg_eq_zero, neg_sq]
theorem lt_one (x : ℝ) : flat x < 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · rw [zero]; exact one_pos
  · rw [ne h, Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
/-- As e^(1/x²) is above 1 + 1/x². -/
theorem lt_self {x : ℝ} (h : 0 < x) : flat x < x := by
  have p : 0 < x ^ 2 := by positivity
  have := Real.add_one_le_exp (1 / x ^ 2)
  rw [ne h.ne', neg_div, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) h]
  refine lt_of_lt_of_le ?_ this
  rw [← sub_pos]
  have : 1 / x ^ 2 + 1 - x⁻¹ = (1 - x + x ^ 2) / x ^ 2 := by field_simp; ring
  rw [this]; exact div_pos (by nlinarith [sq_nonneg (x - 1)]) p
theorem one : flat 1 = Real.exp (-1) := by rw [ne one_ne_zero]; norm_num
theorem half : flat (1 / 2) = Real.exp (-4) := by rw [ne (by norm_num)]; norm_num

theorem eq_glue : flat = fun x => expNegInvGlue (x ^ 2) := funext fun x => by
  rcases eq_or_ne x 0 with rfl | h
  · rw [zero, zero_pow two_ne_zero, expNegInvGlue.zero]
  · have : ¬ x ^ 2 ≤ 0 := not_le.mpr (by positivity)
    rw [ne h, expNegInvGlue, ite_eq_right this, neg_div, one_div]
theorem smooth {n : ℕ∞} : ContDiff ℝ n flat := by
  rw [eq_glue]; exact expNegInvGlue.contDiff.comp (contDiff_id.pow 2)
/-- Near 0, a power series that is not 0 is xⁿ g(x) for some n, where g(0) is not 0. But the flat
function gets smaller than each power of x. -/
theorem not_analyticAt : ¬ AnalyticAt ℝ flat 0 := fun h => by
  rcases h.eventually_eq_zero_or_eventually_ne_zero with z | _
  · obtain ⟨x, z, n⟩ := ((z.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := nhdsWithin 0 {0}ᶜ)
    exact (pos n).ne' z
  · have z : ¬ ∀ᶠ x in nhds (0 : ℝ), flat x = 0 := fun z => by
      obtain ⟨x, z, n⟩ := ((z.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := nhdsWithin 0 {0}ᶜ)
      exact (pos n).ne' z
    obtain ⟨n, g, a, g0, e⟩ := h.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr z
    refine g0 (tendsto_nhds_unique (a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (f := g) ?_ (l := nhdsWithin 0 {0}ᶜ))
    have sq : Filter.Tendsto (fun x : ℝ => x ^ 2) (nhds 0) (nhds 0) := by
      have := (continuous_pow 2 (M := ℝ)).tendsto 0; rwa [zero_pow two_ne_zero] at this
    have t := (expNegInvGlue.tendsto_polynomial_inv_mul_zero (Polynomial.X ^ n)).comp sq
    have t := ((continuous_pow n (M := ℝ)).tendsto 0).mul t
    rw [mul_zero] at t
    refine (t.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x e n0
    have n0 : x ≠ 0 := n0
    have e : flat x = x ^ n * g x := by simpa using e
    show x ^ n * (Polynomial.eval (x ^ 2)⁻¹ (Polynomial.X ^ n) * expNegInvGlue (x ^ 2)) = g x
    rw [← congrFun eq_glue x, e, Polynomial.eval_pow, Polynomial.eval_X]
    have p := pow_ne_zero n n0
    rw [inv_pow, ← pow_mul, mul_comm 2 n, pow_mul, pow_two]; field_simp
theorem analyticAt {x : ℝ} (h : x ≠ 0) : AnalyticAt ℝ flat x := by
  have : flat =ᶠ[nhds x] fun x => Real.exp (-1 / x ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds h] with y hy using ne hy
  refine AnalyticAt.congr ?_ this.symm
  have d : ContDiffAt ℝ ⊤ (fun x : ℝ => -1 / x ^ 2) x :=
    contDiffAt_const.div (contDiffAt_id.pow 2) (pow_ne_zero 2 h)
  exact (Real.contDiff_exp.contDiffAt.comp x d).analyticAt
end Flat
end Odbas
