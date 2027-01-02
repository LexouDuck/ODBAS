import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.ComplexAsymptotes
import Odbas.ComplexOrbits
import Odbas.ComplexSlopes
import Odbas.Domains
import Odbas.FarAway
import Odbas.NearMisses
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℂ, …⁻¹) -/

namespace unary.complex.inv
open Odbas Odbas.Domains

private theorem one : (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) 1 1 := by norm_num
private theorem minus : (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) (-1) (-1) := by norm_num
private theorem two : (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) 2 (1 / 2) := by norm_num
private theorem injective' {a b x : ℂ} (h : a ≠ 0 ∧ a⁻¹ = x) (k : b ≠ 0 ∧ b⁻¹ = x) : a = b :=
  inv_injective (h.2.trans k.2.symm)
private theorem regular : Regular (fun a : ℂ => a ≠ 0) (·⁻¹) := ⟨fun _ h => contDiffAt_inv _ h⟩

theorem well_defined : PartialUnary.WellDefined (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  wellDefined

theorem closed : ¬ PartialUnary.Closed (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  not_closed (a := 0) (not_not.mpr rfl)

theorem closed_except : PartialUnary.Except.Closed (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) 0 :=
  fun a h => ⟨a⁻¹, h, rfl⟩

theorem identity : ¬ PartialUnary.Identity (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  not_identity (a := 0) (not_not.mpr rfl)

theorem involutive : ¬ PartialUnary.Involutive (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  not_involutive (a := 0) (not_not.mpr rfl)

theorem involutive_where_defined :
    PartialUnary.WhereDefined.Involutive (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  fun a v ⟨h, e⟩ => by
  subst e; exact ⟨inv_ne_zero h, inv_inv a⟩

theorem has_fixed_point : PartialUnary.HasFixedPoint (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  ⟨1, one⟩

theorem anti_identity : ¬ PartialUnary.AntiIdentity (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  not_antiIdentity one

theorem constant : ¬ PartialUnary.Constant (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  not_constant one (b := 2) (by norm_num)

theorem idempotent : ¬ PartialUnary.Idempotent (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  not_idempotent two (by norm_num)

theorem unipotent : ¬ PartialUnary.Unipotent (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  not_unipotent one one (b := 0) (not_not.mpr rfl)

theorem potent : PartialUnary.Potent (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  fun a => ⟨1, fun v => by
  constructor
  · rintro ⟨_, ⟨_, ⟨_, rfl, h, rfl⟩, _, rfl⟩, _, rfl⟩; exact ⟨h, (inv_inv _).symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨a, ⟨a⁻¹, ⟨a, rfl, h, rfl⟩, inv_ne_zero h, inv_inv a⟩, h, rfl⟩⟩

theorem injective : PartialUnary.Injective (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  fun _ _ _ h k => injective' h k

theorem surjective : ¬ PartialUnary.Surjective (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  fun h => by obtain ⟨x, d, h⟩ := h 0; exact inv_ne_zero d h

theorem surjective_except :
    PartialUnary.Except.Surjective (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) 0 :=
  fun a h => ⟨a⁻¹, inv_ne_zero h, inv_inv a⟩

theorem even : ¬ PartialUnary.Even (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  not_even one (by norm_num)

theorem odd : PartialUnary.Odd (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  fun a x ⟨h, e⟩ => ⟨neg_ne_zero.mpr h, by rw [inv_neg, e]⟩

theorem periodic : ¬ PartialUnary.Periodic (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  not_periodic (fun _ _ _ h k => injective' h k) one

theorem additive : ¬ PartialUnary.Additive (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  not_additive one minus fun h => absurd (add_neg_cancel 1) h.1

theorem multiplicative : PartialUnary.Multiplicative (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  fun a b x y ⟨h, e⟩ ⟨k, i⟩ =>
  ⟨mul_ne_zero h k, by rw [mul_inv, e, i]⟩

theorem continuous : PartialUnary.Continuous (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  regular.continuous

theorem differentiable : PartialUnary.Differentiable (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  regular.differentiable

theorem continuously_differentiable :
    PartialUnary.ContinuouslyDifferentiable (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  regular.continuouslyDifferentiable

theorem smooth : PartialUnary.Smooth (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) := regular.smooth

theorem analytic : PartialUnary.Analytic (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  regular.analytic

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  Twice.two 1 (-1) (one) (minus) (by norm_num)

theorem eventually_periodic :
    PartialUnary.EventuallyPeriodic (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  Orbits.inverse

theorem exponential : ¬ PartialUnary.Exponential (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  SumsProducts.partial_exponential one one fun h => by have h := h.2; norm_num at h

theorem logarithmic : ¬ PartialUnary.Logarithmic (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined one one_ne_zero

theorem isometry : ¬ PartialUnary.Isometry (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 1) ⟨one_ne_zero, inv_one⟩ (b := 2) (y := 2⁻¹) ⟨two_ne_zero, rfl⟩ (by norm_num [Complex.dist_eq])

theorem uniformly_continuous :
    ¬ PartialUnary.UniformlyContinuous (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  ComplexSlopes.inv

theorem lipschitz : ¬ PartialUnary.Lipschitz (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  fun h => uniformly_continuous (Steepness.uniform_part h)

theorem vertically_asymptotic :
    PartialUnary.VerticallyAsymptotic (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  FarAway.pole 0 FarAway.not_zero FarAway.inv_up

theorem horizontally_asymptotic :
    PartialUnary.HorizontallyAsymptotic (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  ⟨0, _, rfl, FarAway.tends_part (FarAway.leaves 0) Filter.tendsto_inv₀_cobounded⟩

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℂ → ℂ → Prop) :=
  FarAway.not_oblique_complex (FarAway.slow_on FarAway.self FarAway.complex_far (fun n => n + 1) (fun n => (n + 1)⁻¹) (FarAway.away fun n => by rw [FarAway.size]; linarith) (fun n => ⟨Nat.cast_add_one_ne_zero n, rfl⟩) FarAway.inv_small_complex)

end unary.complex.inv
