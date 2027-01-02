import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Analysis
import Odbas.ComplexAsymptotes
import Odbas.ComplexLogarithms
import Odbas.ComplexOrbits
import Odbas.ComplexSlopes
import Odbas.FarAway
import Odbas.FixedPoints
import Odbas.NearMisses
import Odbas.Twice
import Odbas.UnaryPart
import Proofs.unary.real.exp2

/-! (ℂ, 2^{…}) -/

namespace unary.complex.exp2
open Odbas

/-- For a real number, it is that of ℝ. -/
private theorem part : UnaryPart.Of (fun a => 2 ^ a : ℂ → ℂ) (fun a => 2 ^ a : ℝ → ℝ) Complex.ofReal := by
  refine ⟨fun h => Complex.ofReal_injective h, fun a => ?_⟩
  have := Complex.ofReal_cpow zero_le_two a; rw [Complex.ofReal_ofNat] at this; exact this.symm
private theorem formula (z : ℂ) : (2 : ℂ) ^ z = Complex.exp (Complex.log 2 * z) := Complex.cpow_def_of_ne_zero two_ne_zero z
private theorem ln_ne : Complex.log 2 ≠ 0 := ComplexLogarithms.k_ne ComplexLogarithms.two
private theorem nonzero (z : ℂ) : (2 : ℂ) ^ z ≠ 0 := by rw [formula]; exact Complex.exp_ne_zero _
private noncomputable def p : ℂ := 2 * Real.pi * Complex.I / Complex.log 2
private theorem p_ne : p ≠ 0 := div_ne_zero Complex.two_pi_I_ne_zero ln_ne
private theorem turn (z : ℂ) : (2 : ℂ) ^ (z + p) = 2 ^ z := by
  rw [formula, formula, mul_add, p, mul_div_cancel₀ _ ln_ne]; exact Complex.exp_periodic _

theorem well_defined : Unary.WellDefined (fun a => 2 ^ a : ℂ → ℂ) := fun _ _ h => by rw [h]

theorem closed : Unary.Closed (fun a => 2 ^ a : ℂ → ℂ) := fun _ => ⟨_, rfl⟩

theorem identity : ¬ Unary.Identity (fun a => 2 ^ a : ℂ → ℂ) :=
  UnaryPart.identity part unary.real.exp2.identity

theorem constant : ¬ Unary.Constant (fun a => 2 ^ a : ℂ → ℂ) :=
  UnaryPart.constant part unary.real.exp2.constant

theorem idempotent : ¬ Unary.Idempotent (fun a => 2 ^ a : ℂ → ℂ) :=
  UnaryPart.idempotent part unary.real.exp2.idempotent

theorem unipotent : ¬ Unary.Unipotent (fun a => 2 ^ a : ℂ → ℂ) :=
  UnaryPart.unipotent part unary.real.exp2.unipotent

theorem potent : ¬ Unary.Potent (fun a => 2 ^ a : ℂ → ℂ) :=
  UnaryPart.potent part unary.real.exp2.potent

theorem additive : ¬ Unary.Additive (fun a => 2 ^ a : ℂ → ℂ) :=
  UnaryPart.additive part Complex.ofReal_add unary.real.exp2.additive

theorem multiplicative : ¬ Unary.Multiplicative (fun a => 2 ^ a : ℂ → ℂ) :=
  UnaryPart.multiplicative part Complex.ofReal_mul unary.real.exp2.multiplicative

theorem even : ¬ Unary.Even (fun a => 2 ^ a : ℂ → ℂ) :=
  UnaryPart.even part Complex.ofReal_neg unary.real.exp2.even

theorem odd : ¬ Unary.Odd (fun a => 2 ^ a : ℂ → ℂ) :=
  UnaryPart.odd part Complex.ofReal_neg unary.real.exp2.odd

theorem surjective : ¬ Unary.Surjective (fun a => 2 ^ a : ℂ → ℂ) :=
  fun h => by obtain ⟨x, h⟩ := h 0; exact nonzero x h

theorem surjective_except : Unary.Except.Surjective (fun a => 2 ^ a : ℂ → ℂ) 0 :=
  fun a h => ⟨Complex.log a / Complex.log 2, by
  show (2 : ℂ) ^ _ = a
  rw [formula, mul_div_cancel₀ _ ln_ne, Complex.exp_log h]⟩

theorem periodic : Unary.Periodic (fun a => 2 ^ a : ℂ → ℂ) := ⟨p, p_ne, turn⟩

theorem injective : ¬ Unary.Injective (fun a => 2 ^ a : ℂ → ℂ) :=
  fun h => h p 0 p_ne (by have := turn 0; rwa [zero_add] at this)

theorem has_fixed_point : Unary.HasFixedPoint (fun a => 2 ^ a : ℂ → ℂ) := by
  -- log₂ has one
  obtain ⟨z, n, e⟩ := ComplexLogarithms.hasFixedPoint ComplexLogarithms.two
  refine ⟨z, ?_⟩
  rw [div_eq_iff ln_ne] at e
  show (2 : ℂ) ^ z = z
  rw [formula, mul_comm, ← e, Complex.exp_log n]

theorem analytic : Unary.Analytic (fun a => 2 ^ a : ℂ → ℂ) := fun a => by
  have : (fun a => 2 ^ a : ℂ → ℂ) = fun a => Complex.exp (Complex.log 2 * a) := funext formula
  rw [this]; exact analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun a => 2 ^ a : ℂ → ℂ) :=
  by
  obtain ⟨c, e, c1, c2⟩ := ComplexLogarithms.two.real
  obtain ⟨z, i, h, k⟩ := FixedPoints.log c1 c2
  rw [← e] at h k
  have exp {z : ℂ} (h : ComplexLogarithms.L (Complex.log 2) z z) : (2 : ℂ) ^ z = z := by
    have := (div_eq_iff ln_ne).mp h.2
    rw [formula, mul_comm, ← this, Complex.exp_log h.1]
  exact FixedPoints.conj (f := fun a b => (2 : ℂ) ^ a = b) (exp h) i (exp k)

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic (fun a => 2 ^ a : ℂ → ℂ) :=
  Orbits.of_real (fun r => by
    have := Complex.ofReal_cpow zero_le_two r; push_cast at this; exact this.symm) Orbits.real_exp2

theorem exponential : Unary.Exponential (fun a => 2 ^ a : ℂ → ℂ) :=
  fun a b => Complex.cpow_add a b two_ne_zero

theorem uniformly_continuous : ¬ Unary.UniformlyContinuous (fun a => 2 ^ a : ℂ → ℂ) :=
  ComplexSlopes.exp2

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun a => 2 ^ a : ℂ → ℂ) :=
  FarAway.continuous (continuous_const_cpow 2)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun a => 2 ^ a : ℂ → ℂ) :=
  FarAway.total_h (FarAway.periodic_complex (p := 2 * Real.pi * Complex.I / Complex.log 2) FarAway.exp2_period (fun a x => by simp only [PartialUnary.graph, FarAway.exp2_turn])
    (Complex.cpow_zero _)
    (FarAway.exp2_one) (by norm_num))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun a => 2 ^ a : ℂ → ℂ) :=
  FarAway.total_o (FarAway.periodic_complex_slant (p := 2 * Real.pi * Complex.I / Complex.log 2) FarAway.exp2_period (fun a x => by simp only [PartialUnary.graph, FarAway.exp2_turn])
    (Complex.cpow_zero _))

end unary.complex.exp2
