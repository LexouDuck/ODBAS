import Odbas.HypercomplexExp
import Odbas.HypercomplexFixed
import Odbas.HypercomplexOrbits
import Odbas.HypercomplexSums
import Odbas.NearMisses

/-! (𝕆, exp) -/

namespace unary.octonion.exp
open Odbas Odbas.Hypercomplex

private theorem unit : ∃ i : Odbas.Octonion, i * i = -1 :=
  ⟨Octonion.i, by ext <;> simp [Octonion.i]⟩

theorem well_defined :
    Unary.WellDefined (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) :=
  fun _ _ h => by rw [h]

theorem closed : Unary.Closed (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) :=
  Exp.hasFixedPoint unit

theorem periodic : ¬ Unary.Periodic (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) :=
  Exp.not_periodic (i := Octonion.i) (j := (up ⟨0, 0, 1, 0⟩ : Octonion)) (by ext <;> simp [Octonion.i]) (by ext <;> simp [up])
    fun z h => by have := congrArg (fun a : Odbas.Octonion => a.fst.imJ) h; simp [slice, Octonion.i, up] at this

theorem constant : ¬ Unary.Constant (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) :=
  Exp.not_constant unit

theorem idempotent :
    ¬ Unary.Idempotent (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) :=
  Exp.not_idempotent unit

theorem unipotent : ¬ Unary.Unipotent (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) :=
  Exp.not_unipotent unit

theorem potent : ¬ Unary.Potent (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) :=
  Exp.not_potent unit

theorem identity : ¬ Unary.Identity (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) :=
  Exp.not_identity unit

theorem even : ¬ Unary.Even (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) :=
  Exp.not_even unit

theorem odd : ¬ Unary.Odd (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) :=
  Exp.not_odd unit

theorem additive : ¬ Unary.Additive (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) :=
  Exp.not_additive unit

theorem multiplicative :
    ¬ Unary.Multiplicative (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) :=
  Exp.not_multiplicative unit

theorem injective : ¬ Unary.Injective (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) :=
  Exp.not_injective unit

theorem surjective :
    ¬ Unary.Surjective (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) :=
  Exp.not_surjective unit

theorem surjective_except :
    Unary.Except.Surjective (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) 0 :=
  Exp.surjective_except unit

theorem has_unique_fixed_point :
    ¬ Unary.HasUniqueFixedPoint (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) :=
  Exp.not_hasUniqueFixedPoint unit

theorem eventually_periodic :
    ¬ Unary.EventuallyPeriodic (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) :=
  Orbits.hyper_exp unit

theorem exponential : ¬ Unary.Exponential (Odbas.Hypercomplex.exp : Odbas.Octonion → Odbas.Octonion) :=
  Exp.not_exponential (i := (⟨⟨0, 1, 0, 0⟩, 0⟩ : Odbas.Octonion)) (j := (⟨⟨0, 0, 1, 0⟩, 0⟩ : Odbas.Octonion))
    (by ext <;> simp) (by ext <;> simp) (by ext <;> simp)

end unary.octonion.exp
