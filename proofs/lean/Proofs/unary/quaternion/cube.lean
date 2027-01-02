import Mathlib.Tactic.NormNum
import Odbas.Analysis
import Odbas.HypercomplexOrbits
import Odbas.NumberPowers
import Odbas.Slices
import Odbas.SumsProducts
import Odbas.Twice
import Proofs.unary.complex.cube

/-! (ℍ, …³) -/

namespace unary.quaternion.cube
open Odbas Odbas.Hypercomplex

private theorem power : Power (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) 3 where
  unit := ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℝ), by ext <;> simp⟩
  same h z := by simp only [pow_succ, pow_zero, one_mul, slice_mul h]
  ne := by decide

theorem well_defined : Unary.WellDefined (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) :=
  fun _ _ h => by rw [h]

theorem closed : Unary.Closed (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) :=
  ⟨0, by simp⟩

theorem identity : ¬ Unary.Identity (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) :=
  power.part.elim fun _ p => UnaryPart.identity p unary.complex.cube.identity

theorem constant : ¬ Unary.Constant (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) :=
  power.part.elim fun _ p => UnaryPart.constant p unary.complex.cube.constant

theorem involutive : ¬ Unary.Involutive (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) :=
  power.part.elim fun _ p => UnaryPart.involutive p unary.complex.cube.involutive

theorem idempotent : ¬ Unary.Idempotent (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) :=
  power.part.elim fun _ p => UnaryPart.idempotent p unary.complex.cube.idempotent

theorem unipotent : ¬ Unary.Unipotent (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) :=
  power.part.elim fun _ p => UnaryPart.unipotent p unary.complex.cube.unipotent

theorem potent : ¬ Unary.Potent (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) :=
  power.part.elim fun _ p => UnaryPart.potent p unary.complex.cube.potent

theorem injective : ¬ Unary.Injective (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) :=
  power.part.elim fun _ p => UnaryPart.injective p unary.complex.cube.injective

theorem additive : ¬ Unary.Additive (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) :=
  power.not_additive unary.complex.cube.additive

theorem odd : Unary.Odd (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) := power.odd (by decide)

theorem even : ¬ Unary.Even (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) :=
  power.not_even unary.complex.cube.even

theorem periodic : ¬ Unary.Periodic (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) :=
  power.not_periodic

theorem surjective : Unary.Surjective (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) :=
  power.surjective

theorem multiplicative : ¬ Unary.Multiplicative (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) :=
  fun h => by
  have := congrArg (·.imK) (h ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩)
  norm_num [pow_succ] at this

theorem has_unique_fixed_point :
    ¬ Unary.HasUniqueFixedPoint (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) :=
  Twice.two 0 1 (by norm_num) (by norm_num) (zero_ne_one)

theorem eventually_periodic :
    ¬ Unary.EventuallyPeriodic (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) :=
  Orbits.hyper_powers power (by norm_num)

theorem exponential : ¬ Unary.Exponential (fun a => a ^ 3 : Quaternion ℝ → Quaternion ℝ) :=
  SumsProducts.not_exponential (by norm_num) (1) (by norm_num)

end unary.quaternion.cube
