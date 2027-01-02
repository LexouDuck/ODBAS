import Odbas.Analysis
import Odbas.HypercomplexOrbits
import Odbas.Slices
import Odbas.SumsProducts
import Odbas.Twice
import Proofs.unary.complex.square
import Proofs.unary.octonion.square

/-! (𝕊, …²) -/

namespace unary.sedenion.square
open Odbas Odbas.Hypercomplex

private theorem power : Power (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) 2 :=
  second_power ⟨(up Octonion.i), by ext <;> simp [up, Octonion.i]⟩

theorem well_defined :
    Unary.WellDefined (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  fun _ _ h => by rw [h]

theorem closed : Unary.Closed (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  ⟨0, mul_zero _⟩

theorem identity :
    ¬ Unary.Identity (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.identity p unary.complex.square.identity

theorem constant :
    ¬ Unary.Constant (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.constant p unary.complex.square.constant

theorem involutive :
    ¬ Unary.Involutive (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.involutive p unary.complex.square.involutive

theorem idempotent :
    ¬ Unary.Idempotent (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.idempotent p unary.complex.square.idempotent

theorem unipotent :
    ¬ Unary.Unipotent (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.unipotent p unary.complex.square.unipotent

theorem potent : ¬ Unary.Potent (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.potent p unary.complex.square.potent

theorem injective :
    ¬ Unary.Injective (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.injective p unary.complex.square.injective

theorem additive :
    ¬ Unary.Additive (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  power.not_additive unary.complex.square.additive

theorem even : Unary.Even (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  power.even (by decide)

theorem odd : ¬ Unary.Odd (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  power.not_odd unary.complex.square.odd

theorem periodic :
    ¬ Unary.Periodic (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  power.not_periodic

theorem surjective :
    Unary.Surjective (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  power.surjective

theorem multiplicative :
    ¬ Unary.Multiplicative (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  not_multiplicative_up
    second_up unary.octonion.square.multiplicative

theorem has_unique_fixed_point :
    ¬ Unary.HasUniqueFixedPoint (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  Twice.two 0 1 (by simp [second, third, fourth]) (by simp [second, third, fourth]) (zero_ne_one)

theorem eventually_periodic :
    ¬ Unary.EventuallyPeriodic (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  Orbits.hyper_powers power (by norm_num)

theorem exponential :
    ¬ Unary.Exponential (Odbas.Hypercomplex.second : Odbas.Sedenion → Odbas.Sedenion) :=
  SumsProducts.not_exponential (by simp [second, third, fourth]) (1) (by simp [second, third, fourth])

end unary.sedenion.square
