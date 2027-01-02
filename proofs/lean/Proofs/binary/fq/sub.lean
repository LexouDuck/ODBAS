import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Symmetries

/-! (𝔽_q, −) -/

namespace binary.fq.sub
open Odbas
variable (F : Type) [Field F] [Finite F]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· - ·) : F → F → F) := Generic.sub_closed

theorem left_unital :
    ¬ ∀ (F : Type) [Field F] [Finite F], Binary.LeftUnital ((· - ·) : F → F → F) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance) (by decide)

theorem right_unital : Binary.RightUnital ((· - ·) : F → F → F) := Generic.sub_rightUnital

theorem weakly_inversible : Binary.WeaklyInversible ((· - ·) : F → F → F) :=
  Generic.sub_weaklyInversible

theorem associative :
    ¬ ∀ (F : Type) [Field F] [Finite F], Binary.Associative ((· - ·) : F → F → F) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance) (by decide)

theorem flexible : ¬ ∀ (F : Type) [Field F] [Finite F], Binary.Flexible ((· - ·) : F → F → F) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance) (by decide)

theorem commutative :
    ¬ ∀ (F : Type) [Field F] [Finite F], Binary.Commutative ((· - ·) : F → F → F) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance) (by decide)

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· - ·) : F → F → F) :=
  Generic.sub_not_leftAbsorbant one_ne_zero

theorem right_absorbant : ¬ Binary.RightAbsorbant ((· - ·) : F → F → F) :=
  Generic.sub_not_rightAbsorbant one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· - ·) : F → F → F) :=
  Generic.sub_not_idempotent one_ne_zero

theorem unipotent : Binary.Unipotent ((· - ·) : F → F → F) := Generic.sub_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· - ·) : F → F → F) :=
  Generic.sub_not_leftZeropotent one_ne_zero

theorem right_zeropotent : ¬ Binary.RightZeropotent ((· - ·) : F → F → F) :=
  Generic.sub_not_rightZeropotent one_ne_zero

theorem well_defined : Binary.WellDefined ((· - ·) : F → F → F) := Generic.sub_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· - ·) : F → F → F) :=
  Generic.sub_not_leftUnar one_ne_zero

theorem right_unar : ¬ Binary.RightUnar ((· - ·) : F → F → F) :=
  Generic.sub_not_rightUnar one_ne_zero

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· - ·) : F → F → F) :=
  Generic.sub_not_leftAutodistributive one_ne_zero

theorem right_autodistributive : ¬ Binary.RightAutodistributive ((· - ·) : F → F → F) :=
  Generic.sub_not_rightAutodistributive one_ne_zero

theorem left_alternative :
    ¬ ∀ (F : Type) [Field F] [Finite F], Binary.LeftAlternative ((· - ·) : F → F → F) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance) (by decide)

theorem right_alternative :
    ¬ ∀ (F : Type) [Field F] [Finite F], Binary.RightAlternative ((· - ·) : F → F → F) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance) (by decide)

theorem medial : Binary.Medial ((· - ·) : F → F → F) := Generic.sub_medial

theorem jordan_identity : Binary.JordanIdentity ((· - ·) : F → F → F) :=
  Generic.sub_jordanIdentity

theorem left_divisible : Binary.LeftDivisible ((· - ·) : F → F → F) := Generic.sub_leftDivisible

theorem right_divisible : Binary.RightDivisible ((· - ·) : F → F → F) :=
  Generic.sub_rightDivisible

theorem uniquely_regular : Binary.UniquelyRegular ((· - ·) : F → F → F) :=
  Generic.sub_uniquelyRegular

theorem power_associative :
    ¬ ∀ (F : Type) [Field F] [Finite F], Binary.PowerAssociative ((· - ·) : F → F → F) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance 1 0 1) (by decide)

theorem moufang : ¬ ∀ (F : Type) [Field F] [Finite F], Binary.Moufang ((· - ·) : F → F → F) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance 1 0 0) (by decide)

theorem left_involutory :
    ∀ (F : Type) [Field F] [Finite F], Binary.LeftInvolutory ((· - ·) : F → F → F) :=
  fun F _ _ => fun a b => sub_sub_cancel a b

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem rigid : ¬ ∀ (F : Type) [Field F] [Finite F], Binary.Rigid ((· - ·) : F → F → F) :=
  fun h => Symmetries.not_rigid (-·) (by decide) (by decide) (a := (1 : ZMod 3)) (by decide) (h (ZMod 3))

end binary.fq.sub
