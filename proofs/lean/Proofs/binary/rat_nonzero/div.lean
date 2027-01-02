import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Symmetries

/-! (ℚ*, ÷) -/

namespace binary.rat_nonzero.div
open Odbas

private abbrev two : Additive ℚˣ := Additive.ofMul (Units.mk0 2 two_ne_zero)
private theorem two_ne : two ≠ 0 := fun h => by
  have : (2 : ℚ) = 1 := congrArg (fun x : ℚˣ => x.val) h
  norm_num at this
private theorem four_ne : two + two ≠ 0 := fun h => by
  have : (2 * 2 : ℚ) = 1 := congrArg (fun x : ℚˣ => x.val) h
  norm_num at this

theorem closed : Binary.Closed ((· / ·) : ℚˣ → ℚˣ → ℚˣ) := Generic.sub_closed (G := Additive ℚˣ)

theorem left_unital : ¬ Binary.LeftUnital ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_not_leftUnital (G := Additive ℚˣ) four_ne

theorem right_unital : Binary.RightUnital ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_rightUnital (G := Additive ℚˣ)

theorem weakly_inversible : Binary.WeaklyInversible ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_weaklyInversible (G := Additive ℚˣ)

theorem associative : ¬ Binary.Associative ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_not_associative (G := Additive ℚˣ) four_ne

theorem flexible : ¬ Binary.Flexible ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_not_flexible (G := Additive ℚˣ) four_ne

theorem commutative : ¬ Binary.Commutative ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_not_commutative (G := Additive ℚˣ) four_ne

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_not_leftAbsorbant (G := Additive ℚˣ) two_ne

theorem right_absorbant : ¬ Binary.RightAbsorbant ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_not_rightAbsorbant (G := Additive ℚˣ) two_ne

theorem idempotent : ¬ Binary.Idempotent ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_not_idempotent (G := Additive ℚˣ) two_ne

theorem unipotent : Binary.Unipotent ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_unipotent (G := Additive ℚˣ)

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_not_leftZeropotent (G := Additive ℚˣ) two_ne

theorem right_zeropotent : ¬ Binary.RightZeropotent ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_not_rightZeropotent (G := Additive ℚˣ) two_ne

theorem well_defined : Binary.WellDefined ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_wellDefined (G := Additive ℚˣ)

theorem left_unar : ¬ Binary.LeftUnar ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_not_leftUnar (G := Additive ℚˣ) two_ne

theorem right_unar : ¬ Binary.RightUnar ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_not_rightUnar (G := Additive ℚˣ) two_ne

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_not_leftAutodistributive (G := Additive ℚˣ) two_ne

theorem right_autodistributive : ¬ Binary.RightAutodistributive ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_not_rightAutodistributive (G := Additive ℚˣ) two_ne

theorem left_alternative : ¬ Binary.LeftAlternative ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_not_leftAlternative (G := Additive ℚˣ) four_ne

theorem right_alternative : ¬ Binary.RightAlternative ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_not_rightAlternative (G := Additive ℚˣ) four_ne

theorem medial : Binary.Medial ((· / ·) : ℚˣ → ℚˣ → ℚˣ) := Generic.sub_medial (G := Additive ℚˣ)

theorem jordan_identity : Binary.JordanIdentity ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_jordanIdentity (G := Additive ℚˣ)

theorem left_divisible : Binary.LeftDivisible ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_leftDivisible (G := Additive ℚˣ)

theorem right_divisible : Binary.RightDivisible ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_rightDivisible (G := Additive ℚˣ)

theorem uniquely_regular : Binary.UniquelyRegular ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_uniquelyRegular (G := Additive ℚˣ)

theorem power_associative : ¬ Binary.PowerAssociative ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_not_powerAssociative (G := Additive ℚˣ) four_ne

theorem moufang : ¬ Binary.Moufang ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Generic.sub_not_moufang (G := Additive ℚˣ) four_ne

theorem left_involutory : Binary.LeftInvolutory ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  fun a b => div_div_cancel a b

theorem rigid : ¬ Binary.Rigid ((· / ·) : ℚˣ → ℚˣ → ℚˣ) :=
  Symmetries.not_rigid (·⁻¹) inv_inv (fun a b => by show (a / b)⁻¹ = a⁻¹ / b⁻¹; rw [inv_div_inv, inv_div]) (a := Units.mk0 2 two_ne_zero) fun h => by
    have h := congrArg (fun x => x.val * 2) h
    norm_num at h

end binary.rat_nonzero.div
