import Mathlib.Analysis.Quaternion
import Odbas.HypercomplexOrbits
import Odbas.HypercomplexRoots
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℍ, ⁴√…) -/

namespace unary.quaternion.fourth_root
open Odbas Odbas.Hypercomplex

private theorem p : Power (Hypercomplex.fourth : Quaternion ℝ → Quaternion ℝ) 4 :=
  fourth_power ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℝ), by ext <;> simp⟩

theorem well_defined :
    PartialUnary.WellDefined (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Domains.wellDefined

theorem closed :
    ¬ PartialUnary.Closed (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Domains.not_closed Roots.no

theorem identity :
    ¬ PartialUnary.Identity (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Domains.not_identity Roots.no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Domains.not_involutive Roots.no

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Roots.hasFixedPoint p

theorem injective :
    PartialUnary.Injective (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Roots.injective p

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Domains.not_antiIdentity (Roots.one p)

theorem constant :
    ¬ PartialUnary.Constant (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Roots.not_constant p

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Roots.not_unipotent p

theorem even :
    ¬ PartialUnary.Even (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Roots.not_even p

theorem odd :
    ¬ PartialUnary.Odd (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Roots.not_odd p

theorem periodic :
    ¬ PartialUnary.Periodic (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Roots.not_periodic p

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Roots.not_multiplicative p

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Roots.not_idempotent p (by decide)

theorem additive :
    ¬ PartialUnary.Additive (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Roots.not_additive p (by decide)

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Roots.not_surjective p (by decide)

theorem potent :
    ¬ PartialUnary.Potent (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Roots.not_potent p (by decide)

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Twice.two 0 1 (by simpa using Roots.real p le_rfl) (Roots.one p) zero_ne_one

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Orbits.hyper_roots p (by norm_num)

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  SumsProducts.partial_exponential_zero well_defined (by simpa using Roots.real p le_rfl) (Roots.one p) one_ne_zero

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined (Roots.one p) one_ne_zero

theorem isometry :
    ¬ PartialUnary.Isometry (fun a b => Odbas.Hypercomplex.NotNegative a ∧ Odbas.Hypercomplex.root 4 a = b : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Steepness.not_isometry_part (Roots.real p zero_le_one) (Roots.real p zero_le_two) (by
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, ← sub_smul, norm_smul, norm_smul, norm_one]; norm_num)

end unary.quaternion.fourth_root
