import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Analysis
import Odbas.ComplexAsymptotes
import Odbas.ComplexOrbits
import Odbas.ComplexSlopes
import Odbas.FarAway
import Odbas.FixedPoints
import Odbas.SumsProducts
import Odbas.Twice
import Odbas.UnaryPart
import Proofs.unary.real.sin

/-! (ℂ, sin) -/

namespace unary.complex.sin
open Odbas

/-- For a real number, it is that of ℝ. -/
private theorem part : UnaryPart.Of Complex.sin Real.sin Complex.ofReal :=
  ⟨fun h => Complex.ofReal_injective h, fun a => (Complex.ofReal_sin a).symm⟩

theorem well_defined : Unary.WellDefined Complex.sin := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Complex.sin := fun _ => ⟨_, rfl⟩

theorem identity : ¬ Unary.Identity Complex.sin := UnaryPart.identity part unary.real.sin.identity

theorem constant : ¬ Unary.Constant Complex.sin := UnaryPart.constant part unary.real.sin.constant

theorem idempotent : ¬ Unary.Idempotent Complex.sin :=
  UnaryPart.idempotent part unary.real.sin.idempotent

theorem unipotent : ¬ Unary.Unipotent Complex.sin :=
  UnaryPart.unipotent part unary.real.sin.unipotent

theorem potent : ¬ Unary.Potent Complex.sin := UnaryPart.potent part unary.real.sin.potent

theorem additive : ¬ Unary.Additive Complex.sin :=
  UnaryPart.additive part Complex.ofReal_add unary.real.sin.additive

theorem multiplicative : ¬ Unary.Multiplicative Complex.sin :=
  UnaryPart.multiplicative part Complex.ofReal_mul unary.real.sin.multiplicative

theorem injective : ¬ Unary.Injective Complex.sin :=
  UnaryPart.injective part unary.real.sin.injective

theorem even : ¬ Unary.Even Complex.sin :=
  UnaryPart.even part Complex.ofReal_neg unary.real.sin.even

theorem has_fixed_point : Unary.HasFixedPoint Complex.sin := ⟨0, Complex.sin_zero⟩

theorem surjective : Unary.Surjective Complex.sin := Complex.sin_surjective

theorem odd : Unary.Odd Complex.sin := Complex.sin_neg

theorem periodic : Unary.Periodic Complex.sin :=
  ⟨2 * Real.pi, by simp [Real.pi_ne_zero], Complex.sin_add_two_pi⟩

theorem analytic : Unary.Analytic Complex.sin :=
  fun _ => (Complex.contDiff_sin (n := ⊤)).contDiffAt.analyticAt

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Complex.sin :=
  FixedPoints.sin_second.elim fun z ⟨n, h⟩ => Twice.two 0 z Complex.sin_zero h n.symm

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic Complex.sin :=
  Orbits.of_real (fun r => (Complex.ofReal_sin r).symm) Orbits.real_sin

theorem exponential : ¬ Unary.Exponential Complex.sin :=
  SumsProducts.not_exponential Complex.sin_zero (Real.pi / 2) (by simp)

theorem uniformly_continuous : ¬ Unary.UniformlyContinuous Complex.sin :=
  ComplexSlopes.sin

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Complex.sin :=
  FarAway.continuous Complex.continuous_sin

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Complex.sin :=
  FarAway.total_h (FarAway.periodic_complex (p := 2 * Real.pi) FarAway.two_pi (fun a x => by simp only [PartialUnary.graph, Complex.sin_add_two_pi])
    (Complex.sin_zero)
    (Complex.sin_pi_div_two) (by norm_num))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Complex.sin :=
  FarAway.total_o (FarAway.periodic_complex_slant (p := 2 * Real.pi) FarAway.two_pi (fun a x => by simp only [PartialUnary.graph, Complex.sin_add_two_pi])
    (Complex.sin_zero))

end unary.complex.sin
