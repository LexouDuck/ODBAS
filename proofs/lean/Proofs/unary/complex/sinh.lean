import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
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
import Proofs.unary.real.sinh

/-! (ℂ, sinh) -/

namespace unary.complex.sinh
open Odbas

/-- For a real number, it is that of ℝ. -/
private theorem part : UnaryPart.Of Complex.sinh Real.sinh Complex.ofReal :=
  ⟨fun h => Complex.ofReal_injective h, fun a => (Complex.ofReal_sinh a).symm⟩

theorem well_defined : Unary.WellDefined Complex.sinh := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Complex.sinh := fun _ => ⟨_, rfl⟩

theorem identity : ¬ Unary.Identity Complex.sinh :=
  UnaryPart.identity part unary.real.sinh.identity

theorem constant : ¬ Unary.Constant Complex.sinh :=
  UnaryPart.constant part unary.real.sinh.constant

theorem idempotent : ¬ Unary.Idempotent Complex.sinh :=
  UnaryPart.idempotent part unary.real.sinh.idempotent

theorem unipotent : ¬ Unary.Unipotent Complex.sinh :=
  UnaryPart.unipotent part unary.real.sinh.unipotent

theorem potent : ¬ Unary.Potent Complex.sinh := UnaryPart.potent part unary.real.sinh.potent

theorem additive : ¬ Unary.Additive Complex.sinh :=
  UnaryPart.additive part Complex.ofReal_add unary.real.sinh.additive

theorem multiplicative : ¬ Unary.Multiplicative Complex.sinh :=
  UnaryPart.multiplicative part Complex.ofReal_mul unary.real.sinh.multiplicative

theorem even : ¬ Unary.Even Complex.sinh :=
  UnaryPart.even part Complex.ofReal_neg unary.real.sinh.even

theorem has_fixed_point : Unary.HasFixedPoint Complex.sinh := ⟨0, Complex.sinh_zero⟩

theorem injective : ¬ Unary.Injective Complex.sinh :=
  fun h => h (2 * Real.pi * Complex.I) 0 (by simp [Real.pi_ne_zero]) (by
  simpa using Complex.sinh_periodic 0)

theorem surjective : Unary.Surjective Complex.sinh := fun a => by
  -- sinh(i z) = i sin(z)
  obtain ⟨z, h⟩ := Complex.sin_surjective (-(a * Complex.I))
  exact ⟨z * Complex.I, by rw [Complex.sinh_mul_I, h]; linear_combination -a * Complex.I_sq⟩

theorem odd : Unary.Odd Complex.sinh := Complex.sinh_neg

theorem periodic : Unary.Periodic Complex.sinh :=
  ⟨2 * Real.pi * Complex.I, by simp [Real.pi_ne_zero], Complex.sinh_periodic⟩

theorem analytic : Unary.Analytic Complex.sinh :=
  fun _ => (Complex.contDiff_sinh (n := ⊤)).contDiffAt.analyticAt

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Complex.sinh :=
  FixedPoints.sinh_second.elim fun z ⟨n, h⟩ => Twice.two 0 z Complex.sinh_zero h n.symm

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic Complex.sinh :=
  Orbits.of_real (fun r => (Complex.ofReal_sinh r).symm) Orbits.real_sinh

theorem exponential : ¬ Unary.Exponential Complex.sinh :=
  SumsProducts.not_exponential Complex.sinh_zero 1 (by rw [← Complex.ofReal_one, ← Complex.ofReal_sinh]; exact_mod_cast (Real.sinh_pos_iff.mpr one_pos).ne')

theorem uniformly_continuous : ¬ Unary.UniformlyContinuous Complex.sinh :=
  ComplexSlopes.sinh

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Complex.sinh :=
  FarAway.continuous Complex.continuous_sinh

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Complex.sinh :=
  FarAway.total_h (FarAway.periodic_complex (p := 2 * Real.pi * Complex.I) Complex.two_pi_I_ne_zero (fun a x => by simp only [PartialUnary.graph, FarAway.sinh_turn])
    (Complex.sinh_zero)
    (FarAway.sinh_one) Complex.I_ne_zero.symm)

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Complex.sinh :=
  FarAway.total_o (FarAway.periodic_complex_slant (p := 2 * Real.pi * Complex.I) Complex.two_pi_I_ne_zero (fun a x => by simp only [PartialUnary.graph, FarAway.sinh_turn])
    (Complex.sinh_zero))

end unary.complex.sinh
