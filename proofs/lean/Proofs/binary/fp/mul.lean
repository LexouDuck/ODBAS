import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (𝔽ₚ, ×) -/

namespace binary.fp.mul
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· * ·) : ZMod p → ZMod p → ZMod p) := Generic.mul_closed

theorem unital : Binary.Unital ((· * ·) : ZMod p → ZMod p → ZMod p) := Generic.mul_unital

theorem left_inversible : ¬ Binary.LeftInversible ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_not_leftInversible

theorem right_inversible : ¬ Binary.RightInversible ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_not_rightInversible

theorem left_cancellative : ¬ Binary.LeftCancellative ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_not_leftCancellative

theorem right_cancellative : ¬ Binary.RightCancellative ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_not_rightCancellative

theorem associative : Binary.Associative ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_associative

theorem commutative : Binary.Commutative ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_commutative

theorem absorbant : Binary.Absorbant ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_absorbant

theorem idempotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Idempotent ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_not_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_not_leftZeropotent

theorem right_zeropotent : ¬ Binary.RightZeropotent ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_not_rightZeropotent

theorem well_defined : Binary.WellDefined ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_not_leftUnar

theorem right_unar : ¬ Binary.RightUnar ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_not_rightUnar

theorem left_autodistributive :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftAutodistributive ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem right_autodistributive :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.RightAutodistributive ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem uniquely_regular : Binary.UniquelyRegular ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_uniquelyRegular

end binary.fp.mul
