import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Analysis
import Odbas.ComplexAsymptotes
import Odbas.ComplexOrbits
import Odbas.ComplexSlopes
import Odbas.FarAway
import Odbas.FixedPoints
import Odbas.Twice
import Odbas.UnaryPart
import Proofs.unary.real.cos

/-! (ℂ, cos) -/

namespace unary.complex.cos
open Odbas

/-- For a real number, it is that of ℝ. -/
private theorem part : UnaryPart.Of Complex.cos Real.cos Complex.ofReal :=
  ⟨fun h => Complex.ofReal_injective h, fun a => (Complex.ofReal_cos a).symm⟩

theorem well_defined : Unary.WellDefined Complex.cos := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Complex.cos := fun _ => ⟨_, rfl⟩

theorem identity : ¬ Unary.Identity Complex.cos := UnaryPart.identity part unary.real.cos.identity

theorem constant : ¬ Unary.Constant Complex.cos := UnaryPart.constant part unary.real.cos.constant

theorem idempotent : ¬ Unary.Idempotent Complex.cos :=
  UnaryPart.idempotent part unary.real.cos.idempotent

theorem unipotent : ¬ Unary.Unipotent Complex.cos :=
  UnaryPart.unipotent part unary.real.cos.unipotent

theorem potent : ¬ Unary.Potent Complex.cos := UnaryPart.potent part unary.real.cos.potent

theorem additive : ¬ Unary.Additive Complex.cos :=
  UnaryPart.additive part Complex.ofReal_add unary.real.cos.additive

theorem multiplicative : ¬ Unary.Multiplicative Complex.cos :=
  UnaryPart.multiplicative part Complex.ofReal_mul unary.real.cos.multiplicative

theorem injective : ¬ Unary.Injective Complex.cos :=
  UnaryPart.injective part unary.real.cos.injective

theorem odd : ¬ Unary.Odd Complex.cos := UnaryPart.odd part Complex.ofReal_neg unary.real.cos.odd

theorem has_fixed_point : Unary.HasFixedPoint Complex.cos := by
  obtain ⟨x, h⟩ := unary.real.cos.has_fixed_point
  exact ⟨x, by rw [← Complex.ofReal_cos, h]⟩

theorem surjective : Unary.Surjective Complex.cos := Complex.cos_surjective

theorem even : Unary.Even Complex.cos := Complex.cos_neg

theorem periodic : Unary.Periodic Complex.cos :=
  ⟨2 * Real.pi, by simp [Real.pi_ne_zero], Complex.cos_add_two_pi⟩

theorem analytic : Unary.Analytic Complex.cos :=
  fun _ => (Complex.contDiff_cos (n := ⊤)).contDiffAt.analyticAt

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Complex.cos :=
  FixedPoints.cos_second.elim fun z ⟨i, h⟩ => FixedPoints.conj (f := fun a b => Complex.cos a = b) h i (by
    have := congrArg (starRingEnd ℂ) h; rwa [← Complex.cos_conj] at this)

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic Complex.cos :=
  Orbits.of_real (fun r => (Complex.ofReal_cos r).symm) Orbits.real_cos

theorem exponential : ¬ Unary.Exponential Complex.cos :=
  fun h => by have := h (Real.pi / 2) (Real.pi / 2); rw [add_halves] at this; norm_num at this

theorem uniformly_continuous : ¬ Unary.UniformlyContinuous Complex.cos :=
  ComplexSlopes.cos

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Complex.cos :=
  FarAway.continuous Complex.continuous_cos

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Complex.cos :=
  FarAway.total_h (FarAway.periodic_complex (p := 2 * Real.pi) FarAway.two_pi (fun a x => by simp only [PartialUnary.graph, Complex.cos_add_two_pi])
    (Complex.cos_zero)
    (Complex.cos_pi_div_two) (by norm_num))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Complex.cos :=
  FarAway.total_o (FarAway.periodic_complex_slant (p := 2 * Real.pi) FarAway.two_pi (fun a x => by simp only [PartialUnary.graph, Complex.cos_add_two_pi])
    (Complex.cos_zero))

end unary.complex.cos
