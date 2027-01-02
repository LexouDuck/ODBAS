import Odbas.ComplexLogarithms
import Odbas.ComplexOrbits
import Odbas.FixedPoints
import Odbas.NearMisses
import Odbas.Twice

/-! (ℂ, log₁₀) -/

namespace unary.complex.log10
open Odbas

theorem well_defined :
    PartialUnary.WellDefined (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  Domains.wellDefined

theorem injective :
    PartialUnary.Injective (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.injective ComplexLogarithms.ten

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.hasFixedPoint ComplexLogarithms.ten

theorem closed :
    ¬ PartialUnary.Closed (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  Domains.not_closed ComplexLogarithms.no

theorem closed_except :
    PartialUnary.Except.Closed (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) 0 :=
  fun _ h => ⟨_, h, rfl⟩

theorem identity :
    ¬ PartialUnary.Identity (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  Domains.not_identity ComplexLogarithms.no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  Domains.not_involutive ComplexLogarithms.no

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_antiIdentity ComplexLogarithms.ten

theorem constant :
    ¬ PartialUnary.Constant (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_constant ComplexLogarithms.ten

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_idempotent ComplexLogarithms.ten

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_unipotent ComplexLogarithms.ten

theorem potent :
    ¬ PartialUnary.Potent (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_potent ComplexLogarithms.ten

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_surjective ComplexLogarithms.ten

theorem periodic :
    ¬ PartialUnary.Periodic (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_periodic ComplexLogarithms.ten

theorem even :
    ¬ PartialUnary.Even (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_even ComplexLogarithms.ten

theorem odd :
    ¬ PartialUnary.Odd (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_odd ComplexLogarithms.ten

theorem additive :
    ¬ PartialUnary.Additive (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_additive ComplexLogarithms.ten

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_multiplicative ComplexLogarithms.ten

theorem continuous :
    ¬ PartialUnary.Continuous (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_continuous ComplexLogarithms.ten

theorem differentiable :
    ¬ PartialUnary.Differentiable (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_differentiable ComplexLogarithms.ten

theorem continuously_differentiable :
    ¬ PartialUnary.ContinuouslyDifferentiable (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_continuouslyDifferentiable ComplexLogarithms.ten

theorem smooth :
    ¬ PartialUnary.Smooth (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_smooth ComplexLogarithms.ten

theorem analytic :
    ¬ PartialUnary.Analytic (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_analytic ComplexLogarithms.ten

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  by
  obtain ⟨c, e, c1, c2⟩ := ComplexLogarithms.ten.real
  obtain ⟨z, i, h, k⟩ := FixedPoints.log c1 c2
  rw [← e] at h k
  exact FixedPoints.conj h i k

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  Orbits.logs ComplexLogarithms.ten

end unary.complex.log10
