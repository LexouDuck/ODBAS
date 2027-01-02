import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Symmetries

/-! (ℝ*, ÷) -/

namespace binary.real_nonzero.div
open Odbas

private noncomputable abbrev two : Additive ℝˣ := Additive.ofMul (Units.mk0 2 two_ne_zero)
private theorem two_ne : two ≠ 0 := fun h => by
  have : (2 : ℝ) = 1 := congrArg (fun x : ℝˣ => x.val) h
  norm_num at this
private theorem four_ne : two + two ≠ 0 := fun h => by
  have : (2 * 2 : ℝ) = 1 := congrArg (fun x : ℝˣ => x.val) h
  norm_num at this

theorem closed : Binary.Closed ((· / ·) : ℝˣ → ℝˣ → ℝˣ) := Generic.sub_closed (G := Additive ℝˣ)

theorem left_unital : ¬ Binary.LeftUnital ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_not_leftUnital (G := Additive ℝˣ) four_ne

theorem right_unital : Binary.RightUnital ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_rightUnital (G := Additive ℝˣ)

theorem weakly_inversible : Binary.WeaklyInversible ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_weaklyInversible (G := Additive ℝˣ)

theorem associative : ¬ Binary.Associative ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_not_associative (G := Additive ℝˣ) four_ne

theorem flexible : ¬ Binary.Flexible ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_not_flexible (G := Additive ℝˣ) four_ne

theorem commutative : ¬ Binary.Commutative ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_not_commutative (G := Additive ℝˣ) four_ne

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_not_leftAbsorbant (G := Additive ℝˣ) two_ne

theorem right_absorbant : ¬ Binary.RightAbsorbant ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_not_rightAbsorbant (G := Additive ℝˣ) two_ne

theorem idempotent : ¬ Binary.Idempotent ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_not_idempotent (G := Additive ℝˣ) two_ne

theorem unipotent : Binary.Unipotent ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_unipotent (G := Additive ℝˣ)

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_not_leftZeropotent (G := Additive ℝˣ) two_ne

theorem right_zeropotent : ¬ Binary.RightZeropotent ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_not_rightZeropotent (G := Additive ℝˣ) two_ne

theorem well_defined : Binary.WellDefined ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_wellDefined (G := Additive ℝˣ)

theorem left_unar : ¬ Binary.LeftUnar ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_not_leftUnar (G := Additive ℝˣ) two_ne

theorem right_unar : ¬ Binary.RightUnar ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_not_rightUnar (G := Additive ℝˣ) two_ne

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_not_leftAutodistributive (G := Additive ℝˣ) two_ne

theorem right_autodistributive : ¬ Binary.RightAutodistributive ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_not_rightAutodistributive (G := Additive ℝˣ) two_ne

theorem left_alternative : ¬ Binary.LeftAlternative ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_not_leftAlternative (G := Additive ℝˣ) four_ne

theorem right_alternative : ¬ Binary.RightAlternative ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_not_rightAlternative (G := Additive ℝˣ) four_ne

theorem medial : Binary.Medial ((· / ·) : ℝˣ → ℝˣ → ℝˣ) := Generic.sub_medial (G := Additive ℝˣ)

theorem jordan_identity : Binary.JordanIdentity ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_jordanIdentity (G := Additive ℝˣ)

theorem left_divisible : Binary.LeftDivisible ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_leftDivisible (G := Additive ℝˣ)

theorem right_divisible : Binary.RightDivisible ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_rightDivisible (G := Additive ℝˣ)

theorem uniquely_regular : Binary.UniquelyRegular ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_uniquelyRegular (G := Additive ℝˣ)

theorem power_associative : ¬ Binary.PowerAssociative ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_not_powerAssociative (G := Additive ℝˣ) four_ne

theorem moufang : ¬ Binary.Moufang ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Generic.sub_not_moufang (G := Additive ℝˣ) four_ne

theorem left_involutory : Binary.LeftInvolutory ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  fun a b => div_div_cancel a b

theorem rigid : ¬ Binary.Rigid ((· / ·) : ℝˣ → ℝˣ → ℝˣ) :=
  Symmetries.not_rigid (·⁻¹) inv_inv (fun a b => by show (a / b)⁻¹ = a⁻¹ / b⁻¹; rw [inv_div_inv, inv_div]) (a := Units.mk0 2 two_ne_zero) fun h => by
    have h := congrArg (fun x => x.val * 2) h
    norm_num at h

end binary.real_nonzero.div
