import Mathlib.Analysis.Quaternion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.HypercomplexExp
import Odbas.HypercomplexFixed
import Odbas.HypercomplexOrbits
import Odbas.HypercomplexSums
import Odbas.Steepness

/-! (ℍ, ln) -/

namespace unary.quaternion.ln
open Odbas Odbas.Hypercomplex

private theorem unit : ∃ i : Quaternion ℝ, i * i = -1 :=
  ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℝ), by ext <;> simp⟩

theorem well_defined :
    PartialUnary.WellDefined (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Domains.wellDefined

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Log.hasFixedPoint unit

theorem injective :
    PartialUnary.Injective (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Log.injective unit

theorem closed :
    ¬ PartialUnary.Closed (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Domains.not_closed Log.no

theorem identity :
    ¬ PartialUnary.Identity (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Domains.not_identity Log.no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Domains.not_involutive Log.no

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Log.not_antiIdentity unit

theorem constant :
    ¬ PartialUnary.Constant (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Log.not_constant unit

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Log.not_idempotent unit

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Log.not_unipotent unit

theorem potent :
    ¬ PartialUnary.Potent (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Log.not_potent unit

theorem even :
    ¬ PartialUnary.Even (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Log.not_even unit

theorem odd :
    ¬ PartialUnary.Odd (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Log.not_odd unit

theorem periodic :
    ¬ PartialUnary.Periodic (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Log.not_periodic unit

theorem additive :
    ¬ PartialUnary.Additive (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Log.not_additive unit

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Log.not_multiplicative unit

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Log.not_surjective unit

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Log.not_hasUniqueFixedPoint unit

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Orbits.hyper_log unit

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  SumsProducts.partial_exponential (Log.one unit) (Log.one unit) fun h => by
    rw [mul_zero] at h
    exact Log.one_ne unit (add_eq_left.mp (Log.injective unit _ _ _ h (Log.one unit)))

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Log.not_logarithmic unit

theorem isometry :
    ¬ PartialUnary.Isometry (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Steepness.not_isometry_part (Log.real unit 2) (Log.one unit) (by
    have := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
    have e : Real.exp 2 • (1 : Quaternion ℝ) - 1 = (Real.exp 2 - 1) • 1 := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, dist_eq_norm, e, sub_zero, norm_smul, norm_smul, norm_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < Real.exp 2 - 1 by linarith)]
    norm_num; intro; linarith)

end unary.quaternion.ln
