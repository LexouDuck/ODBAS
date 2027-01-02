import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Symmetries

/-! (ℤₚ, −) -/

namespace binary.padic_int.sub
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_closed

theorem left_unital : ¬ Binary.LeftUnital ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_not_leftUnital (x := 1) (by norm_num)

theorem right_unital : Binary.RightUnital ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_rightUnital

theorem weakly_inversible : Binary.WeaklyInversible ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_weaklyInversible

theorem associative : ¬ Binary.Associative ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_not_associative (x := 1) (by norm_num)

theorem flexible : ¬ Binary.Flexible ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_not_flexible (x := 1) (by norm_num)

theorem commutative : ¬ Binary.Commutative ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_not_commutative (x := 1) (by norm_num)

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_not_leftAbsorbant one_ne_zero

theorem right_absorbant :
    ¬ Binary.RightAbsorbant ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_not_rightAbsorbant one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_not_idempotent one_ne_zero

theorem unipotent : Binary.Unipotent ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_unipotent

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_not_leftZeropotent one_ne_zero

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_not_rightZeropotent one_ne_zero

theorem well_defined : Binary.WellDefined ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_not_leftUnar one_ne_zero

theorem right_unar : ¬ Binary.RightUnar ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_not_rightUnar one_ne_zero

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_not_leftAutodistributive one_ne_zero

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_not_rightAutodistributive one_ne_zero

theorem left_alternative :
    ¬ Binary.LeftAlternative ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_not_leftAlternative (x := 1) (by norm_num)

theorem right_alternative :
    ¬ Binary.RightAlternative ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_not_rightAlternative (x := 1) (by norm_num)

theorem medial : Binary.Medial ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_medial

theorem jordan_identity :
    Binary.JordanIdentity ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_jordanIdentity

theorem left_divisible : Binary.LeftDivisible ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_leftDivisible

theorem right_divisible :
    Binary.RightDivisible ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_rightDivisible

theorem uniquely_regular :
    Binary.UniquelyRegular ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_uniquelyRegular

theorem power_associative :
    ¬ Binary.PowerAssociative ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_not_powerAssociative (x := 1) (by norm_num)

theorem moufang : ¬ Binary.Moufang ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.sub_not_moufang (x := 1) (by norm_num)

theorem left_involutory :
    ∀ (p : ℕ) [Fact p.Prime], Binary.LeftInvolutory ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  fun p _ => fun a b => sub_sub_cancel a b

theorem rigid :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Binary.Rigid ((· - ·) : PadicInt p → PadicInt p → PadicInt p) :=
  fun p _ => Symmetries.not_rigid (-·) neg_neg (fun a b => by show -(a - b) = -a - -b; rw [neg_sub_neg, neg_sub]) (a := 1) fun h => two_ne_zero (α := ℤ_[p]) (by
    rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp h.symm)

end binary.padic_int.sub
