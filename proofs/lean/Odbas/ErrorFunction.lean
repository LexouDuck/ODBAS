import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Odbas.Reals

/-! The error function is analytic: near any number, it is a part of a function on ℂ that has a derivative. -/

namespace Odbas.ErrorFunction

theorem analyticAt (x : ℝ) : AnalyticAt ℝ Reals.erf x := by
  let c : ℂ := ((2 / √Real.pi : ℝ) : ℂ)
  have d : DifferentiableOn ℂ (fun z : ℂ => c * Complex.exp (-z ^ 2)) (Metric.ball (x : ℂ) 1) := by fun_prop
  obtain ⟨F, v, h⟩ := d.isExactOn_ball.with_val_at (x : ℂ) (Reals.erf x : ℂ)
  have inside {t : ℝ} (k : t ∈ Metric.ball x 1) : (t : ℂ) ∈ Metric.ball (x : ℂ) 1 := by
    rw [Metric.mem_ball] at k ⊢; rwa [Complex.isometry_ofReal.dist_eq]
  have same {t : ℝ} (k : t ∈ Metric.ball x 1) : HasDerivAt (fun s : ℝ => (F s).re) (2 / √Real.pi * Real.exp (-t ^ 2)) t := by
    have := (h t (inside k)).real_of_complex
    convert this using 1
    show _ = (((2 / √Real.pi : ℝ) : ℂ) * Complex.exp (-(t : ℂ) ^ 2)).re
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have a : AnalyticAt ℝ (fun s : ℝ => (F s).re) x := by
    have f : AnalyticAt ℂ F x := DifferentiableOn.analyticAt (fun z k => (h z k).differentiableAt.differentiableWithinAt) (Metric.ball_mem_nhds _ one_pos)
    exact (Complex.reCLM.analyticAt _).comp ((f.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x))
  refine a.congr (Filter.eventually_of_mem (Metric.ball_mem_nhds x one_pos) ?_)
  exact Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball x 1).isPreconnected
    (fun t k => (same k).differentiableAt.differentiableWithinAt) (fun t _ => (Reals.erf_hasDerivAt t).differentiableAt.differentiableWithinAt)
    (fun t k => by rw [(same k).deriv, (Reals.erf_hasDerivAt t).deriv]) (Metric.mem_ball_self one_pos) (by show (F x).re = _; rw [v, Complex.ofReal_re])

end Odbas.ErrorFunction
