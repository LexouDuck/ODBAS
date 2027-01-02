import Odbas.HypercomplexExp
import Odbas.HypercomplexFixed
import Odbas.HypercomplexOrbits
import Odbas.HypercomplexSums
import Odbas.NearMisses

/-! (𝕊, exp) -/

namespace unary.sedenion.exp
open Odbas Odbas.Hypercomplex

private theorem unit : ∃ i : Odbas.Sedenion, i * i = -1 :=
  ⟨(up Octonion.i), by ext <;> simp [up, Octonion.i]⟩

theorem well_defined :
    Unary.WellDefined (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) :=
  fun _ _ h => by rw [h]

theorem closed : Unary.Closed (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) :=
  Exp.hasFixedPoint unit

theorem periodic : ¬ Unary.Periodic (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) :=
  Exp.not_periodic (i := (up Octonion.i)) (j := (up (up ⟨0, 0, 1, 0⟩) : Sedenion)) (by ext <;> simp [up, Octonion.i]) (by ext <;> simp [up])
    fun z h => by have := congrArg (fun a : Odbas.Sedenion => a.fst.fst.imJ) h; simp [slice, Octonion.i, up] at this

theorem constant : ¬ Unary.Constant (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) :=
  Exp.not_constant unit

theorem idempotent :
    ¬ Unary.Idempotent (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) :=
  Exp.not_idempotent unit

theorem unipotent : ¬ Unary.Unipotent (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) :=
  Exp.not_unipotent unit

theorem potent : ¬ Unary.Potent (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) :=
  Exp.not_potent unit

theorem identity : ¬ Unary.Identity (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) :=
  Exp.not_identity unit

theorem even : ¬ Unary.Even (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) :=
  Exp.not_even unit

theorem odd : ¬ Unary.Odd (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) :=
  Exp.not_odd unit

theorem additive : ¬ Unary.Additive (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) :=
  Exp.not_additive unit

theorem multiplicative :
    ¬ Unary.Multiplicative (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) :=
  Exp.not_multiplicative unit

theorem injective : ¬ Unary.Injective (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) :=
  Exp.not_injective unit

theorem surjective :
    ¬ Unary.Surjective (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) :=
  Exp.not_surjective unit

theorem surjective_except :
    Unary.Except.Surjective (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) 0 :=
  Exp.surjective_except unit

theorem has_unique_fixed_point :
    ¬ Unary.HasUniqueFixedPoint (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) :=
  Exp.not_hasUniqueFixedPoint unit

theorem eventually_periodic :
    ¬ Unary.EventuallyPeriodic (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) :=
  Orbits.hyper_exp unit

theorem exponential : ¬ Unary.Exponential (Odbas.Hypercomplex.exp : Odbas.Sedenion → Odbas.Sedenion) :=
  Exp.not_exponential (i := (⟨⟨⟨0, 1, 0, 0⟩, 0⟩, 0⟩ : Odbas.Sedenion)) (j := (⟨⟨⟨0, 0, 1, 0⟩, 0⟩, 0⟩ : Odbas.Sedenion))
    (by ext <;> simp) (by ext <;> simp) (by ext <;> simp)

end unary.sedenion.exp
