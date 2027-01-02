import Odbas.Analysis
import Odbas.HypercomplexOrbits
import Odbas.Slices
import Odbas.SumsProducts
import Odbas.Twice
import Proofs.unary.complex.square
import Proofs.unary.quaternion.square

/-! (𝕆, …²) -/

namespace unary.octonion.square
open Odbas Odbas.Hypercomplex

private theorem power : Power (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) 2 :=
  second_power ⟨Octonion.i, by ext <;> simp [Octonion.i]⟩

theorem well_defined :
    Unary.WellDefined (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  fun _ _ h => by rw [h]

theorem closed : Unary.Closed (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  ⟨0, mul_zero _⟩

theorem identity :
    ¬ Unary.Identity (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  power.part.elim fun _ p => UnaryPart.identity p unary.complex.square.identity

theorem constant :
    ¬ Unary.Constant (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  power.part.elim fun _ p => UnaryPart.constant p unary.complex.square.constant

theorem involutive :
    ¬ Unary.Involutive (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  power.part.elim fun _ p => UnaryPart.involutive p unary.complex.square.involutive

theorem idempotent :
    ¬ Unary.Idempotent (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  power.part.elim fun _ p => UnaryPart.idempotent p unary.complex.square.idempotent

theorem unipotent :
    ¬ Unary.Unipotent (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  power.part.elim fun _ p => UnaryPart.unipotent p unary.complex.square.unipotent

theorem potent : ¬ Unary.Potent (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  power.part.elim fun _ p => UnaryPart.potent p unary.complex.square.potent

theorem injective :
    ¬ Unary.Injective (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  power.part.elim fun _ p => UnaryPart.injective p unary.complex.square.injective

theorem additive :
    ¬ Unary.Additive (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  power.not_additive unary.complex.square.additive

theorem even : Unary.Even (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  power.even (by decide)

theorem odd : ¬ Unary.Odd (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  power.not_odd unary.complex.square.odd

theorem periodic :
    ¬ Unary.Periodic (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  power.not_periodic

theorem surjective :
    Unary.Surjective (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  power.surjective

theorem multiplicative :
    ¬ Unary.Multiplicative (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  not_multiplicative_up
    (fun a => by simp only [second, up_mul, pow_two]) unary.quaternion.square.multiplicative

theorem has_unique_fixed_point :
    ¬ Unary.HasUniqueFixedPoint (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  Twice.two 0 1 (by simp [second, third, fourth]) (by simp [second, third, fourth]) (zero_ne_one)

theorem eventually_periodic :
    ¬ Unary.EventuallyPeriodic (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  Orbits.hyper_powers power (by norm_num)

theorem exponential :
    ¬ Unary.Exponential (Odbas.Hypercomplex.second : Odbas.Octonion → Odbas.Octonion) :=
  SumsProducts.not_exponential (by simp [second, third, fourth]) (1) (by simp [second, third, fourth])

end unary.octonion.square
