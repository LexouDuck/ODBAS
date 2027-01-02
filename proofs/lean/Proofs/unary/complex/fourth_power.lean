import Mathlib.Analysis.Analytic.Constructions
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Analysis
import Odbas.ComplexAsymptotes
import Odbas.ComplexOrbits
import Odbas.ComplexRoots
import Odbas.ComplexSlopes
import Odbas.FarAway
import Odbas.NumberPowers
import Odbas.SumsProducts
import Odbas.Twice
import Odbas.UnaryPart
import Proofs.unary.nat.fourth_power

/-! (ℂ, …⁴) -/

namespace unary.complex.fourth_power
open Odbas

private theorem part : UnaryPart.Of (fun a => a ^ 4 : ℂ → ℂ) (fun a : ℕ => a ^ 4) Nat.cast :=
  ⟨fun h => Nat.cast_injective h, fun m => (Nat.cast_pow m 4).symm⟩

theorem well_defined : Unary.WellDefined (fun a => a ^ 4 : ℂ → ℂ) := fun _ _ h => by rw [h]

theorem closed : Unary.Closed (fun a => a ^ 4 : ℂ → ℂ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (fun a => a ^ 4 : ℂ → ℂ) := ⟨0, by simp⟩

theorem identity : ¬ Unary.Identity (fun a => a ^ 4 : ℂ → ℂ) :=
  UnaryPart.identity part unary.nat.fourth_power.identity

theorem constant : ¬ Unary.Constant (fun a => a ^ 4 : ℂ → ℂ) :=
  UnaryPart.constant part unary.nat.fourth_power.constant

theorem involutive : ¬ Unary.Involutive (fun a => a ^ 4 : ℂ → ℂ) :=
  UnaryPart.involutive part unary.nat.fourth_power.involutive

theorem idempotent : ¬ Unary.Idempotent (fun a => a ^ 4 : ℂ → ℂ) :=
  UnaryPart.idempotent part unary.nat.fourth_power.idempotent

theorem unipotent : ¬ Unary.Unipotent (fun a => a ^ 4 : ℂ → ℂ) :=
  UnaryPart.unipotent part unary.nat.fourth_power.unipotent

theorem potent : ¬ Unary.Potent (fun a => a ^ 4 : ℂ → ℂ) :=
  UnaryPart.potent part unary.nat.fourth_power.potent

theorem additive : ¬ Unary.Additive (fun a => a ^ 4 : ℂ → ℂ) :=
  UnaryPart.additive part Nat.cast_add unary.nat.fourth_power.additive

theorem multiplicative : Unary.Multiplicative (fun a => a ^ 4 : ℂ → ℂ) := fun a b => mul_pow a b 4

theorem periodic : ¬ Unary.Periodic (fun a => a ^ 4 : ℂ → ℂ) := fun ⟨p, n, h⟩ => n <| by
  have h : (0 + p) ^ 4 = 0 ^ 4 := h 0
  rw [zero_add, zero_pow (by decide)] at h; exact pow_eq_zero_iff (by decide) |>.mp h

theorem even : Unary.Even (fun a => a ^ 4 : ℂ → ℂ) := fun a => (by decide : Even 4).neg_pow a

theorem odd : ¬ Unary.Odd (fun a => a ^ 4 : ℂ → ℂ) := fun h => absurd (h 1) (by norm_num)

theorem injective : ¬ Unary.Injective (fun a => a ^ 4 : ℂ → ℂ) :=
  fun h => h 1 (-1) (by norm_num) (by norm_num)

theorem analytic : Unary.Analytic (fun a => a ^ 4 : ℂ → ℂ) := fun _ => analyticAt_id.pow 4

theorem surjective : Unary.Surjective (fun a => a ^ 4 : ℂ → ℂ) :=
  fun a => ⟨_, ComplexRoots.root_pow (n := 4) (by decide) a⟩

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun a => a ^ 4 : ℂ → ℂ) :=
  Twice.two 0 1 (by norm_num) (by norm_num) (zero_ne_one)

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic (fun a => a ^ 4 : ℂ → ℂ) :=
  Orbits.of_real (fun r => (Complex.ofReal_pow r 4).symm) (Orbits.powers (K := ℝ) (by norm_num))

theorem exponential : ¬ Unary.Exponential (fun a => a ^ 4 : ℂ → ℂ) :=
  SumsProducts.not_exponential (by norm_num) (1) (by norm_num)

theorem uniformly_continuous : ¬ Unary.UniformlyContinuous (fun a => a ^ 4 : ℂ → ℂ) :=
  ComplexSlopes.fourth_power

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun a => a ^ 4 : ℂ → ℂ) :=
  FarAway.continuous (continuous_pow 4)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun a => a ^ 4 : ℂ → ℂ) :=
  FarAway.total_h (FarAway.not_horizontal_complex (FarAway.flees_on FarAway.self (fun n => n) (fun n => n ^ 4) (FarAway.away fun n => (Complex.norm_natCast n).ge) (fun n => rfl) fun n => by
    rw [norm_pow, Complex.norm_natCast]; exact_mod_cast FarAway.power_up n (k := 4) (by norm_num)))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun a => a ^ 4 : ℂ → ℂ) :=
  FarAway.total_o (FarAway.not_oblique_complex (FarAway.fast_on FarAway.self FarAway.complex_far (fun n => n) (fun n => n ^ 4) (FarAway.away fun n => (Complex.norm_natCast n).ge) (fun n => rfl) fun n => by
    rw [norm_pow, Complex.norm_natCast]; exact_mod_cast FarAway.power_big n (k := 4) (by norm_num)))

end unary.complex.fourth_power
