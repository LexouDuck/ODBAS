import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Symmetries

/-! (ℂ*, ÷) -/

namespace binary.complex_nonzero.div
open Odbas

private noncomputable abbrev two : Additive ℂˣ := Additive.ofMul (Units.mk0 2 two_ne_zero)
private theorem two_ne : two ≠ 0 := fun h => by
  have : (2 : ℂ) = 1 := congrArg (fun x : ℂˣ => x.val) h
  norm_num at this
private theorem four_ne : two + two ≠ 0 := fun h => by
  have : (2 * 2 : ℂ) = 1 := congrArg (fun x : ℂˣ => x.val) h
  norm_num at this

theorem closed : Binary.Closed ((· / ·) : ℂˣ → ℂˣ → ℂˣ) := Generic.sub_closed (G := Additive ℂˣ)

theorem left_unital : ¬ Binary.LeftUnital ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_not_leftUnital (G := Additive ℂˣ) four_ne

theorem right_unital : Binary.RightUnital ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_rightUnital (G := Additive ℂˣ)

theorem weakly_inversible : Binary.WeaklyInversible ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_weaklyInversible (G := Additive ℂˣ)

theorem associative : ¬ Binary.Associative ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_not_associative (G := Additive ℂˣ) four_ne

theorem flexible : ¬ Binary.Flexible ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_not_flexible (G := Additive ℂˣ) four_ne

theorem commutative : ¬ Binary.Commutative ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_not_commutative (G := Additive ℂˣ) four_ne

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_not_leftAbsorbant (G := Additive ℂˣ) two_ne

theorem right_absorbant : ¬ Binary.RightAbsorbant ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_not_rightAbsorbant (G := Additive ℂˣ) two_ne

theorem idempotent : ¬ Binary.Idempotent ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_not_idempotent (G := Additive ℂˣ) two_ne

theorem unipotent : Binary.Unipotent ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_unipotent (G := Additive ℂˣ)

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_not_leftZeropotent (G := Additive ℂˣ) two_ne

theorem right_zeropotent : ¬ Binary.RightZeropotent ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_not_rightZeropotent (G := Additive ℂˣ) two_ne

theorem well_defined : Binary.WellDefined ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_wellDefined (G := Additive ℂˣ)

theorem left_unar : ¬ Binary.LeftUnar ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_not_leftUnar (G := Additive ℂˣ) two_ne

theorem right_unar : ¬ Binary.RightUnar ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_not_rightUnar (G := Additive ℂˣ) two_ne

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_not_leftAutodistributive (G := Additive ℂˣ) two_ne

theorem right_autodistributive : ¬ Binary.RightAutodistributive ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_not_rightAutodistributive (G := Additive ℂˣ) two_ne

theorem left_alternative : ¬ Binary.LeftAlternative ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_not_leftAlternative (G := Additive ℂˣ) four_ne

theorem right_alternative : ¬ Binary.RightAlternative ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_not_rightAlternative (G := Additive ℂˣ) four_ne

theorem medial : Binary.Medial ((· / ·) : ℂˣ → ℂˣ → ℂˣ) := Generic.sub_medial (G := Additive ℂˣ)

theorem jordan_identity : Binary.JordanIdentity ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_jordanIdentity (G := Additive ℂˣ)

theorem left_divisible : Binary.LeftDivisible ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_leftDivisible (G := Additive ℂˣ)

theorem right_divisible : Binary.RightDivisible ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_rightDivisible (G := Additive ℂˣ)

theorem uniquely_regular : Binary.UniquelyRegular ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_uniquelyRegular (G := Additive ℂˣ)

theorem power_associative : ¬ Binary.PowerAssociative ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_not_powerAssociative (G := Additive ℂˣ) four_ne

theorem moufang : ¬ Binary.Moufang ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Generic.sub_not_moufang (G := Additive ℂˣ) four_ne

theorem left_involutory : Binary.LeftInvolutory ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  fun a b => div_div_cancel a b

theorem rigid : ¬ Binary.Rigid ((· / ·) : ℂˣ → ℂˣ → ℂˣ) :=
  Symmetries.not_rigid (·⁻¹) inv_inv (fun a b => by show (a / b)⁻¹ = a⁻¹ / b⁻¹; rw [inv_div_inv, inv_div]) (a := Units.mk0 2 two_ne_zero) fun h => by
    have h := congrArg (fun x => x.val * 2) h
    norm_num at h

end binary.complex_nonzero.div
