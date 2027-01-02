import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue
import Odbas.Analysis
import Odbas.ComplexAsymptotes
import Odbas.ComplexOrbits
import Odbas.ComplexSlopes
import Odbas.FarAway
import Odbas.FixedPoints
import Odbas.Twice
import Odbas.UnaryPart
import Proofs.unary.real.cosh

/-! (ℂ, cosh) -/

namespace unary.complex.cosh
open Odbas

/-- For a real number, it is that of ℝ. -/
private theorem part : UnaryPart.Of Complex.cosh Real.cosh Complex.ofReal :=
  ⟨fun h => Complex.ofReal_injective h, fun a => (Complex.ofReal_cosh a).symm⟩
/-- cosh(x + i y) = cosh(x) cos(y) + i sinh(x) sin(y). For each y between 0 and π/2, there is an x for
which the imaginary part is y; and for one of these y, the real part is x too. -/
private theorem fixed : Unary.HasFixedPoint Complex.cosh := by
  let x (y : ℝ) : ℝ := Real.arsinh (Real.sinc y)⁻¹
  have p := Real.pi_pos
  have pos {y : ℝ} (h : y ∈ Set.Icc 0 (Real.pi / 2)) : 0 < Real.sinc y :=
    Real.sinc_pos (by rw [abs_of_nonneg h.1]; linarith [h.2])
  have cx : ContinuousOn x (Set.Icc 0 (Real.pi / 2)) :=
    Real.continuous_arsinh.comp_continuousOn (Real.continuous_sinc.continuousOn.inv₀ fun y h => (pos h).ne')
  have c : ContinuousOn (fun y => x y - Real.cosh (x y) * Real.cos y) (Set.Icc 0 (Real.pi / 2)) :=
    cx.sub ((Real.continuous_cosh.comp_continuousOn cx).mul Real.continuous_cos.continuousOn)
  have low : x 0 - Real.cosh (x 0) * Real.cos 0 ≤ 0 := by
    rw [Real.cos_zero, mul_one]; linarith [Hyperbolic.self_lt_cosh (x 0)]
  have high : 0 ≤ x (Real.pi / 2) - Real.cosh (x (Real.pi / 2)) * Real.cos (Real.pi / 2) := by
    rw [Real.cos_pi_div_two, mul_zero, sub_zero]
    exact Real.arsinh_nonneg_iff.mpr (inv_nonneg.mpr (pos ⟨by linarith, le_rfl⟩).le)
  obtain ⟨y, h, k⟩ := intermediate_value_Icc (by linarith) c ⟨low, high⟩
  have k : Real.cosh (x y) * Real.cos y = x y := (sub_eq_zero.mp k).symm
  have s : Real.sinh (x y) * Real.sin y = y := by
    rw [Real.sinh_arsinh]
    rcases eq_or_ne y 0 with rfl | n
    · simp
    · have := (pos h).ne'
      rw [Real.sinc_of_ne_zero n] at this ⊢
      have : Real.sin y ≠ 0 := fun e => this (by rw [e, zero_div])
      field_simp
  refine ⟨x y + y * Complex.I, ?_⟩
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← mul_assoc]
  exact_mod_cast congrArg₂ (fun a b : ℝ => (a + b * Complex.I : ℂ)) k s

theorem well_defined : Unary.WellDefined Complex.cosh := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Complex.cosh := fun _ => ⟨_, rfl⟩

theorem identity : ¬ Unary.Identity Complex.cosh :=
  UnaryPart.identity part unary.real.cosh.identity

theorem constant : ¬ Unary.Constant Complex.cosh :=
  UnaryPart.constant part unary.real.cosh.constant

theorem idempotent : ¬ Unary.Idempotent Complex.cosh :=
  UnaryPart.idempotent part unary.real.cosh.idempotent

theorem unipotent : ¬ Unary.Unipotent Complex.cosh :=
  UnaryPart.unipotent part unary.real.cosh.unipotent

theorem potent : ¬ Unary.Potent Complex.cosh := UnaryPart.potent part unary.real.cosh.potent

theorem additive : ¬ Unary.Additive Complex.cosh :=
  UnaryPart.additive part Complex.ofReal_add unary.real.cosh.additive

theorem multiplicative : ¬ Unary.Multiplicative Complex.cosh :=
  UnaryPart.multiplicative part Complex.ofReal_mul unary.real.cosh.multiplicative

theorem injective : ¬ Unary.Injective Complex.cosh :=
  UnaryPart.injective part unary.real.cosh.injective

theorem odd : ¬ Unary.Odd Complex.cosh :=
  UnaryPart.odd part Complex.ofReal_neg unary.real.cosh.odd

theorem has_fixed_point : Unary.HasFixedPoint Complex.cosh := fixed

theorem surjective : Unary.Surjective Complex.cosh := fun a => by
  -- cosh(i z) = cos(z)
  obtain ⟨z, h⟩ := Complex.cos_surjective a; exact ⟨z * Complex.I, by rw [Complex.cosh_mul_I, h]⟩

theorem even : Unary.Even Complex.cosh := Complex.cosh_neg

theorem periodic : Unary.Periodic Complex.cosh :=
  ⟨2 * Real.pi * Complex.I, by simp [Real.pi_ne_zero], Complex.cosh_periodic⟩

theorem analytic : Unary.Analytic Complex.cosh :=
  fun _ => (Complex.contDiff_cosh (n := ⊤)).contDiffAt.analyticAt

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Complex.cosh :=
  fixed.elim fun z h => FixedPoints.conj (f := fun a b => Complex.cosh a = b) h (fun i => by
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, z = r := ⟨z.re, Complex.ext rfl (by simpa using i)⟩
    have h : Real.cosh r = r := by exact_mod_cast h
    exact (Hyperbolic.self_lt_cosh r).ne' h) (by
    have := congrArg (starRingEnd ℂ) h; rwa [← Complex.cosh_conj] at this)

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic Complex.cosh :=
  Orbits.of_real (fun r => (Complex.ofReal_cosh r).symm) Orbits.real_cosh

theorem exponential : ¬ Unary.Exponential Complex.cosh :=
  fun h => by
    have := h (1 : ℝ) (-1 : ℝ)
    rw [← Complex.ofReal_add, ← Complex.ofReal_cosh, ← Complex.ofReal_cosh, ← Complex.ofReal_cosh, ← Complex.ofReal_mul, Complex.ofReal_inj,
      add_neg_cancel, Real.cosh_zero, Real.cosh_neg] at this
    nlinarith [Real.one_lt_cosh.mpr (one_ne_zero (α := ℝ))]

theorem uniformly_continuous : ¬ Unary.UniformlyContinuous Complex.cosh :=
  ComplexSlopes.cosh

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Complex.cosh :=
  FarAway.continuous Complex.continuous_cosh

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Complex.cosh :=
  FarAway.total_h (FarAway.periodic_complex (p := 2 * Real.pi * Complex.I) Complex.two_pi_I_ne_zero (fun a x => by simp only [PartialUnary.graph, FarAway.cosh_turn])
    (Complex.cosh_zero)
    (FarAway.cosh_one) (by norm_num))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Complex.cosh :=
  FarAway.total_o (FarAway.periodic_complex_slant (p := 2 * Real.pi * Complex.I) Complex.two_pi_I_ne_zero (fun a x => by simp only [PartialUnary.graph, FarAway.cosh_turn])
    (Complex.cosh_zero))

end unary.complex.cosh
