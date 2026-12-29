import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (𝔽_q, ×) -/

namespace binary.fq.mul
open Odbas
variable (F : Type) [Field F] [Finite F]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· * ·) : F → F → F) := Generic.mul_closed

theorem unital : Binary.Unital ((· * ·) : F → F → F) := Generic.mul_unital

theorem left_inversible : ¬ Binary.LeftInversible ((· * ·) : F → F → F) :=
  Generic.mul_not_leftInversible

theorem right_inversible : ¬ Binary.RightInversible ((· * ·) : F → F → F) :=
  Generic.mul_not_rightInversible

theorem left_cancellative : ¬ Binary.LeftCancellative ((· * ·) : F → F → F) :=
  Generic.mul_not_leftCancellative

theorem right_cancellative : ¬ Binary.RightCancellative ((· * ·) : F → F → F) :=
  Generic.mul_not_rightCancellative

theorem associative : Binary.Associative ((· * ·) : F → F → F) := Generic.mul_associative

theorem commutative : Binary.Commutative ((· * ·) : F → F → F) := Generic.mul_commutative

theorem absorbant : Binary.Absorbant ((· * ·) : F → F → F) := Generic.mul_absorbant

theorem idempotent :
    ¬ ∀ (F : Type) [Field F] [Finite F], Binary.Idempotent ((· * ·) : F → F → F) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance) (by decide)

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : F → F → F) := Generic.mul_not_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· * ·) : F → F → F) :=
  Generic.mul_not_leftZeropotent

theorem right_zeropotent : ¬ Binary.RightZeropotent ((· * ·) : F → F → F) :=
  Generic.mul_not_rightZeropotent

theorem well_defined : Binary.WellDefined ((· * ·) : F → F → F) := Generic.mul_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : F → F → F) := Generic.mul_not_leftUnar

theorem right_unar : ¬ Binary.RightUnar ((· * ·) : F → F → F) := Generic.mul_not_rightUnar

theorem left_autodistributive :
    ¬ ∀ (F : Type) [Field F] [Finite F], Binary.LeftAutodistributive ((· * ·) : F → F → F) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance) (by decide)

theorem right_autodistributive :
    ¬ ∀ (F : Type) [Field F] [Finite F], Binary.RightAutodistributive ((· * ·) : F → F → F) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance) (by decide)

theorem uniquely_regular : Binary.UniquelyRegular ((· * ·) : F → F → F) :=
  Generic.mul_uniquelyRegular

end binary.fq.mul
