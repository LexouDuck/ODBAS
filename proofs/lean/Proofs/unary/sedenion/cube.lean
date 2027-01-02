import Odbas.Analysis
import Odbas.HypercomplexOrbits
import Odbas.Slices
import Odbas.SumsProducts
import Odbas.Twice
import Proofs.unary.complex.cube
import Proofs.unary.octonion.cube

/-! (𝕊, …³) -/

namespace unary.sedenion.cube
open Odbas Odbas.Hypercomplex

private theorem power : Power (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) 3 :=
  third_power ⟨(up Octonion.i), by ext <;> simp [up, Octonion.i]⟩

theorem well_defined :
    Unary.WellDefined (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  fun _ _ h => by rw [h]

theorem closed : Unary.Closed (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  ⟨0, mul_zero _⟩

theorem identity : ¬ Unary.Identity (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.identity p unary.complex.cube.identity

theorem constant : ¬ Unary.Constant (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.constant p unary.complex.cube.constant

theorem involutive :
    ¬ Unary.Involutive (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.involutive p unary.complex.cube.involutive

theorem idempotent :
    ¬ Unary.Idempotent (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.idempotent p unary.complex.cube.idempotent

theorem unipotent :
    ¬ Unary.Unipotent (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.unipotent p unary.complex.cube.unipotent

theorem potent : ¬ Unary.Potent (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.potent p unary.complex.cube.potent

theorem injective :
    ¬ Unary.Injective (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  power.part.elim fun _ p => UnaryPart.injective p unary.complex.cube.injective

theorem additive : ¬ Unary.Additive (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  power.not_additive unary.complex.cube.additive

theorem odd : Unary.Odd (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  power.odd (by decide)

theorem even : ¬ Unary.Even (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  power.not_even unary.complex.cube.even

theorem periodic : ¬ Unary.Periodic (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  power.not_periodic

theorem surjective :
    Unary.Surjective (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  power.surjective

theorem multiplicative :
    ¬ Unary.Multiplicative (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  not_multiplicative_up
    third_up unary.octonion.cube.multiplicative

theorem has_unique_fixed_point :
    ¬ Unary.HasUniqueFixedPoint (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  Twice.two 0 1 (by simp [second, third, fourth]) (by simp [second, third, fourth]) (zero_ne_one)

theorem eventually_periodic :
    ¬ Unary.EventuallyPeriodic (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  Orbits.hyper_powers power (by norm_num)

theorem exponential :
    ¬ Unary.Exponential (Odbas.Hypercomplex.third : Odbas.Sedenion → Odbas.Sedenion) :=
  SumsProducts.not_exponential (by simp [second, third, fourth]) (1) (by simp [second, third, fourth])

end unary.sedenion.cube
