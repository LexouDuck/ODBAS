import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.EMetricSpace.Lipschitz
import Odbas.NearMisses

/-! Properties of a function `f : S → S` that are about limits, on ℚ, ℝ or ℂ.

These are Mathlib's own definitions. "Differentiable" is about one variable of S itself, so that
on ℂ it is the complex derivative: z ↦ Re(z) does not have one. -/

namespace Odbas.Unary
open scoped ContDiff
variable {S : Type*} (f : S → S)

abbrev Continuous [TopologicalSpace S] : Prop := _root_.Continuous f
abbrev UniformlyContinuous [UniformSpace S] : Prop := UniformContinuous f
abbrev Lipschitz [PseudoEMetricSpace S] : Prop := ∃ K, LipschitzWith K f
abbrev Isometry [PseudoEMetricSpace S] : Prop := _root_.Isometry f
abbrev Differentiable [NontriviallyNormedField S] : Prop := _root_.Differentiable S f
abbrev ContinuouslyDifferentiable [NontriviallyNormedField S] : Prop := ContDiff S 1 f
abbrev Smooth [NontriviallyNormedField S] : Prop := ContDiff S ∞ f
abbrev Analytic [NontriviallyNormedField S] : Prop := ∀ a, AnalyticAt S f a

/-! For all numbers but one. -/

namespace Except
variable (out : S)

abbrev Continuous [TopologicalSpace S] : Prop := ∀ a, a ≠ out → ContinuousAt f a
abbrev Differentiable [NontriviallyNormedField S] : Prop :=
  ∀ a, a ≠ out → DifferentiableAt S f a
abbrev ContinuouslyDifferentiable [NontriviallyNormedField S] : Prop :=
  ∀ a, a ≠ out → ContDiffAt S 1 f a
abbrev Smooth [NontriviallyNormedField S] : Prop := ∀ a, a ≠ out → ContDiffAt S ∞ f a
abbrev Analytic [NontriviallyNormedField S] : Prop := ∀ a, a ≠ out → AnalyticAt S f a

end Except
end Odbas.Unary

/-! For a function that is not defined everywhere, the limits are taken among the numbers for which
it is: √ is continuous at 0, although there is nothing on the left of it. -/

namespace Odbas.PartialUnary
open scoped ContDiff
variable {S : Type*} (f : S → S → Prop)

/-- The elements for which `f` is defined. -/
abbrev domain : Set S := {a | ∃ x, f a x}
/-- Where `f` is defined, `g` has the same results. -/
abbrev Extends (g : S → S) : Prop := ∀ a x, f a x → g a = x

abbrev Continuous [TopologicalSpace S] : Prop := ∃ g, Extends f g ∧ ContinuousOn g (domain f)
abbrev UniformlyContinuous [UniformSpace S] : Prop :=
  ∃ g, Extends f g ∧ UniformContinuousOn g (domain f)
abbrev Lipschitz [PseudoEMetricSpace S] : Prop := ∃ g K, Extends f g ∧ LipschitzOnWith K g (domain f)
abbrev Isometry [PseudoEMetricSpace S] : Prop := ∀ a b x y, f a x → f b y → edist x y = edist a b
abbrev Differentiable [NontriviallyNormedField S] : Prop :=
  ∃ g, Extends f g ∧ DifferentiableOn S g (domain f)
abbrev ContinuouslyDifferentiable [NontriviallyNormedField S] : Prop :=
  ∃ g, Extends f g ∧ ContDiffOn S 1 g (domain f)
abbrev Smooth [NontriviallyNormedField S] : Prop :=
  ∃ g, Extends f g ∧ ContDiffOn S ∞ g (domain f)
abbrev Analytic [NontriviallyNormedField S] : Prop :=
  ∃ g, Extends f g ∧ AnalyticOn S g (domain f)

namespace Except
variable (out : S)

abbrev Continuous [TopologicalSpace S] : Prop :=
  ∃ g, Extends f g ∧ ∀ a ∈ domain f, a ≠ out → ContinuousWithinAt g (domain f) a
abbrev Differentiable [NontriviallyNormedField S] : Prop :=
  ∃ g, Extends f g ∧ ∀ a ∈ domain f, a ≠ out → DifferentiableWithinAt S g (domain f) a
abbrev ContinuouslyDifferentiable [NontriviallyNormedField S] : Prop :=
  ∃ g, Extends f g ∧ ∀ a ∈ domain f, a ≠ out → ContDiffWithinAt S 1 g (domain f) a
abbrev Smooth [NontriviallyNormedField S] : Prop :=
  ∃ g, Extends f g ∧ ∀ a ∈ domain f, a ≠ out → ContDiffWithinAt S ∞ g (domain f) a
abbrev Analytic [NontriviallyNormedField S] : Prop :=
  ∃ g, Extends f g ∧ ∀ a ∈ domain f, a ≠ out → AnalyticWithinAt S g (domain f) a

end Except

section
variable (f : S → S)

theorem domain_graph : domain (graph f) = Set.univ := Set.eq_univ_of_forall fun a => ⟨f a, rfl⟩
theorem extends_graph (g : S → S) : Extends (graph f) g ↔ g = f :=
  ⟨fun h => funext fun a => h a _ rfl, fun h _ _ e => h ▸ e⟩

example [TopologicalSpace S] : Continuous (graph f) ↔ Unary.Continuous f := by
  simp only [Continuous, extends_graph, exists_eq_left, domain_graph, continuousOn_univ]
example [NontriviallyNormedField S] : Differentiable (graph f) ↔ Unary.Differentiable f := by
  simp only [Differentiable, extends_graph, exists_eq_left, domain_graph, differentiableOn_univ]
example [NontriviallyNormedField S] :
    ContinuouslyDifferentiable (graph f) ↔ Unary.ContinuouslyDifferentiable f := by
  simp only [ContinuouslyDifferentiable, extends_graph, exists_eq_left, domain_graph,
    contDiffOn_univ]
example [NontriviallyNormedField S] : Smooth (graph f) ↔ Unary.Smooth f := by
  simp only [Smooth, extends_graph, exists_eq_left, domain_graph, contDiffOn_univ]
example [NontriviallyNormedField S] : Analytic (graph f) ↔ Unary.Analytic f := by
  simp only [Analytic, extends_graph, exists_eq_left, domain_graph, AnalyticOn,
    analyticWithinAt_univ, Set.mem_univ, true_imp_iff]

end
end Odbas.PartialUnary
