import Mathlib.Analysis.Calculus.ContDiff.Defs
import Odbas.Unary

/-! Properties of a function `f : S → S` that are about limits, on ℚ, ℝ or ℂ.

These are Mathlib's own definitions. "Differentiable" is about one variable of S itself, so that
on ℂ it is the complex derivative: z ↦ Re(z) does not have one. -/

namespace Odbas.Unary
open scoped ContDiff
variable {S : Type*} (f : S → S)

abbrev Continuous [TopologicalSpace S] : Prop := _root_.Continuous f
abbrev Differentiable [NontriviallyNormedField S] : Prop := _root_.Differentiable S f
abbrev ContinuouslyDifferentiable [NontriviallyNormedField S] : Prop := ContDiff S 1 f
abbrev Smooth [NontriviallyNormedField S] : Prop := ContDiff S ∞ f
abbrev Analytic [NontriviallyNormedField S] : Prop := ∀ a, AnalyticAt S f a

end Odbas.Unary
