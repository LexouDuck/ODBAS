import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.LeftRightNhds
import Odbas.Analysis
import Odbas.Functions

/-! |x| and sgn(x) are made of two pieces, which are as smooth as can be, and only meet at 0. -/

namespace Odbas.Pieces
open Filter Topology
open scoped ContDiff

section
variable {K : Type*} [NontriviallyNormedField K] {f g : K → K} {a : K} (h : f =ᶠ[𝓝 a] g)
include h

theorem differentiable (d : DifferentiableAt K g a) : DifferentiableAt K f a :=
  d.congr_of_eventuallyEq h
theorem smooth {n : WithTop ℕ∞} (d : ContDiffAt K n g a) : ContDiffAt K n f a :=
  d.congr_of_eventuallyEq h
theorem analytic (d : AnalyticAt K g a) : AnalyticAt K f a := d.congr h.symm
end

section
variable {K : Type*} [NontriviallyNormedField K] [LinearOrder K] [IsStrictOrderedRing K]
  [OrderTopology K]

theorem sign_near {a : K} (h : a ≠ 0) : ∃ c, (Functions.sign : K → K) =ᶠ[𝓝 a] fun _ => c := by
  rcases h.lt_or_gt with l | l
  · exact ⟨-1, (eventually_lt_nhds l).mono fun x hx => by simp [Functions.sign, hx, hx.not_gt]⟩
  · exact ⟨1, (eventually_gt_nhds l).mono fun x hx => by simp [Functions.sign, hx]⟩
theorem abs_near {a : K} (h : a ≠ 0) :
    ((fun x : K => |x|) =ᶠ[𝓝 a] id) ∨ (fun x : K => |x|) =ᶠ[𝓝 a] fun x => -x := by
  rcases h.lt_or_gt with l | l
  · exact .inr ((eventually_lt_nhds l).mono fun x hx => abs_of_neg hx)
  · exact .inl ((eventually_gt_nhds l).mono fun x hx => abs_of_pos hx)

theorem sign_continuous : Unary.Except.Continuous (Functions.sign : K → K) 0 := fun a h => by
  obtain ⟨c, e⟩ := sign_near h; exact continuousAt_const.congr e.symm
theorem sign_differentiable : Unary.Except.Differentiable (Functions.sign : K → K) 0 :=
  fun a h => by obtain ⟨c, e⟩ := sign_near h; exact differentiable e (differentiableAt_const c)
theorem sign_smooth {n : WithTop ℕ∞} (a : K) (h : a ≠ 0) :
    ContDiffAt K n (Functions.sign : K → K) a := by
  obtain ⟨c, e⟩ := sign_near h; exact smooth e contDiffAt_const
theorem sign_analytic : Unary.Except.Analytic (Functions.sign : K → K) 0 := fun a h => by
  obtain ⟨c, e⟩ := sign_near h; exact analytic e analyticAt_const

theorem abs_differentiable : Unary.Except.Differentiable (fun x : K => |x|) 0 := fun a h =>
  (abs_near h).elim (differentiable · differentiableAt_id)
    (differentiable · differentiableAt_id.neg)
theorem abs_smooth {n : WithTop ℕ∞} (a : K) (h : a ≠ 0) :
    ContDiffAt K n (fun x : K => |x|) a :=
  (abs_near h).elim (smooth · contDiffAt_id) (smooth · contDiffAt_id.neg)
theorem abs_analytic : Unary.Except.Analytic (fun x : K => |x|) 0 := fun a h =>
  (abs_near h).elim (analytic · analyticAt_id) (analytic · analyticAt_id.neg)
end

end Odbas.Pieces
