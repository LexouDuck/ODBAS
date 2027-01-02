import Odbas.Analysis
import Odbas.HypercomplexOrbits
import Odbas.Slices
import Odbas.SumsProducts
import Odbas.Twice
import Proofs.unary.complex.fourth_power
import Proofs.unary.octonion.fourth_power

/-! (𝕊, …⁴) -/

namespace unary.sedenion.fourth_power
open Odbas Odbas.Hypercomplex

private theorem power : Power (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) 4 :=
  fourth_power ⟨(up Octonion.i), by ext <;> simp [up, Octonion.i]⟩

theorem well_defined :
    Unary.WellDefined (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  fun _ _ h => by rw [h]

theorem closed : Unary.Closed (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  ⟨0, mul_zero _⟩

theorem identity :
    ¬ Unary.Identity (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.identity p unary.complex.fourth_power.identity

theorem constant :
    ¬ Unary.Constant (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.constant p unary.complex.fourth_power.constant

theorem involutive :
    ¬ Unary.Involutive (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.involutive p unary.complex.fourth_power.involutive

theorem idempotent :
    ¬ Unary.Idempotent (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.idempotent p unary.complex.fourth_power.idempotent

theorem unipotent :
    ¬ Unary.Unipotent (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.unipotent p unary.complex.fourth_power.unipotent

theorem potent : ¬ Unary.Potent (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.potent p unary.complex.fourth_power.potent

theorem injective :
    ¬ Unary.Injective (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.injective p unary.complex.fourth_power.injective

theorem additive :
    ¬ Unary.Additive (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  power.not_additive unary.complex.fourth_power.additive

theorem even : Unary.Even (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  power.even (by decide)

theorem odd : ¬ Unary.Odd (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  power.not_odd unary.complex.fourth_power.odd

theorem periodic :
    ¬ Unary.Periodic (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  power.not_periodic

theorem surjective :
    Unary.Surjective (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  power.surjective

theorem multiplicative :
    ¬ Unary.Multiplicative (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  not_multiplicative_up
    fourth_up unary.octonion.fourth_power.multiplicative

theorem has_unique_fixed_point :
    ¬ Unary.HasUniqueFixedPoint (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  Twice.two 0 1 (by simp [second, third, fourth]) (by simp [second, third, fourth]) (zero_ne_one)

theorem eventually_periodic :
    ¬ Unary.EventuallyPeriodic (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  Orbits.hyper_powers power (by norm_num)

theorem exponential :
    ¬ Unary.Exponential (Odbas.Hypercomplex.fourth : Odbas.Sedenion → Odbas.Sedenion) :=
  SumsProducts.not_exponential (by simp [second, third, fourth]) (1) (by simp [second, third, fourth])

end unary.sedenion.fourth_power
