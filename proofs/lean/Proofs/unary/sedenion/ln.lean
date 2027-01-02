import Odbas.HypercomplexExp
import Odbas.HypercomplexFixed
import Odbas.HypercomplexOrbits
import Odbas.HypercomplexSums

/-! (𝕊, ln) -/

namespace unary.sedenion.ln
open Odbas Odbas.Hypercomplex

private theorem unit : ∃ i : Odbas.Sedenion, i * i = -1 :=
  ⟨(up Octonion.i), by ext <;> simp [up, Octonion.i]⟩

theorem well_defined :
    PartialUnary.WellDefined (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Domains.wellDefined

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Log.hasFixedPoint unit

theorem injective :
    PartialUnary.Injective (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Log.injective unit

theorem closed :
    ¬ PartialUnary.Closed (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Domains.not_closed Log.no

theorem identity :
    ¬ PartialUnary.Identity (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Domains.not_identity Log.no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Domains.not_involutive Log.no

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Log.not_antiIdentity unit

theorem constant :
    ¬ PartialUnary.Constant (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Log.not_constant unit

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Log.not_idempotent unit

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Log.not_unipotent unit

theorem potent :
    ¬ PartialUnary.Potent (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Log.not_potent unit

theorem even :
    ¬ PartialUnary.Even (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Log.not_even unit

theorem odd :
    ¬ PartialUnary.Odd (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Log.not_odd unit

theorem periodic :
    ¬ PartialUnary.Periodic (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Log.not_periodic unit

theorem additive :
    ¬ PartialUnary.Additive (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Log.not_additive unit

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Log.not_multiplicative unit

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Log.not_surjective unit

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Log.not_hasUniqueFixedPoint unit

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Orbits.hyper_log unit

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  SumsProducts.partial_exponential (Log.one unit) (Log.one unit) fun h => by
    rw [mul_zero] at h
    exact Log.one_ne unit (add_eq_left.mp (Log.injective unit _ _ _ h (Log.one unit)))

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => Odbas.Hypercomplex.HasLog a ∧ Odbas.Hypercomplex.log a = b : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Log.not_logarithmic unit

end unary.sedenion.ln
