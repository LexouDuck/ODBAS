import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Symmetries

/-! (ℤ/nℤ, −) -/

namespace binary.zmod.sub
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· - ·) : ZMod n → ZMod n → ZMod n) := Generic.sub_closed

theorem left_unital :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftUnital ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem right_unital : Binary.RightUnital ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  Generic.sub_rightUnital

theorem weakly_inversible : Binary.WeaklyInversible ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  Generic.sub_weaklyInversible

theorem associative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Associative ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem flexible : ¬ ∀ (n : ℕ) [NeZero n], Binary.Flexible ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem commutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Commutative ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem left_absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAbsorbant ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem right_absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAbsorbant ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem idempotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Idempotent ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem unipotent : Binary.Unipotent ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  Generic.sub_unipotent

theorem left_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZeropotent ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem right_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightZeropotent ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem well_defined : Binary.WellDefined ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  Generic.sub_wellDefined

theorem left_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftUnar ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem right_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightUnar ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem left_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAutodistributive ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem right_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAutodistributive ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem left_alternative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAlternative ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem right_alternative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAlternative ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem medial : Binary.Medial ((· - ·) : ZMod n → ZMod n → ZMod n) := Generic.sub_medial

theorem jordan_identity : Binary.JordanIdentity ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  Generic.sub_jordanIdentity

theorem left_divisible : Binary.LeftDivisible ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  Generic.sub_leftDivisible

theorem right_divisible : Binary.RightDivisible ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  Generic.sub_rightDivisible

theorem uniquely_regular : Binary.UniquelyRegular ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  Generic.sub_uniquelyRegular

theorem power_associative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.PowerAssociative ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3 1 0 1) (by decide)

theorem moufang : ¬ ∀ (n : ℕ) [NeZero n], Binary.Moufang ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3 1 0 0) (by decide)

theorem left_involutory :
    ∀ (n : ℕ) [NeZero n], Binary.LeftInvolutory ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun n _ => fun a b => sub_sub_cancel a b

theorem rigid : ¬ ∀ (n : ℕ) [NeZero n], Binary.Rigid ((· - ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => Symmetries.not_rigid (-·) (by decide) (by decide) (a := (1 : ZMod 3)) (by decide) (h 3)

end binary.zmod.sub
