import Odbas.HypercomplexExp
import Odbas.HypercomplexFixed
import Odbas.HypercomplexOrbits
import Odbas.HypercomplexSums
import Odbas.NearMisses

/-! (ℍ, exp) -/

namespace unary.quaternion.exp
open Odbas Odbas.Hypercomplex

private theorem unit : ∃ i : Quaternion ℝ, i * i = -1 :=
  ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℝ), by ext <;> simp⟩

theorem well_defined : Unary.WellDefined (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) :=
  fun _ _ h => by rw [h]

theorem closed : Unary.Closed (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) :=
  Exp.hasFixedPoint unit

theorem periodic : ¬ Unary.Periodic (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) :=
  Exp.not_periodic (i := (⟨0, 1, 0, 0⟩ : Quaternion ℝ)) (j := (⟨0, 0, 1, 0⟩ : Quaternion ℝ)) (by ext <;> simp) (by ext <;> simp)
    fun z h => by have := congrArg (fun a : Quaternion ℝ => a.imJ) h; simp [slice] at this

theorem constant : ¬ Unary.Constant (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) :=
  Exp.not_constant unit

theorem idempotent : ¬ Unary.Idempotent (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) :=
  Exp.not_idempotent unit

theorem unipotent : ¬ Unary.Unipotent (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) :=
  Exp.not_unipotent unit

theorem potent : ¬ Unary.Potent (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) :=
  Exp.not_potent unit

theorem identity : ¬ Unary.Identity (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) :=
  Exp.not_identity unit

theorem even : ¬ Unary.Even (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) :=
  Exp.not_even unit

theorem odd : ¬ Unary.Odd (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) :=
  Exp.not_odd unit

theorem additive : ¬ Unary.Additive (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) :=
  Exp.not_additive unit

theorem multiplicative :
    ¬ Unary.Multiplicative (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) :=
  Exp.not_multiplicative unit

theorem injective : ¬ Unary.Injective (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) :=
  Exp.not_injective unit

theorem surjective : ¬ Unary.Surjective (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) :=
  Exp.not_surjective unit

theorem surjective_except :
    Unary.Except.Surjective (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) 0 :=
  Exp.surjective_except unit

theorem has_unique_fixed_point :
    ¬ Unary.HasUniqueFixedPoint (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) :=
  Exp.not_hasUniqueFixedPoint unit

theorem eventually_periodic :
    ¬ Unary.EventuallyPeriodic (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) :=
  Orbits.hyper_exp unit

theorem exponential : ¬ Unary.Exponential (Odbas.Hypercomplex.exp : Quaternion ℝ → Quaternion ℝ) :=
  Exp.not_exponential (i := (⟨0, 1, 0, 0⟩ : Quaternion ℝ)) (j := (⟨0, 0, 1, 0⟩ : Quaternion ℝ))
    (by ext <;> simp) (by ext <;> simp) (by ext <;> simp)

end unary.quaternion.exp
