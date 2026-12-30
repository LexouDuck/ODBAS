import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (ℚₚ, ×), partly from the first drafts of these proofs -/

namespace binary.padic_rat.mul
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· * ·) : Padic p → Padic p → Padic p) := Generic.mul_closed

theorem unital : Binary.Unital ((· * ·) : Padic p → Padic p → Padic p) := Generic.mul_unital

theorem left_inversible : ¬ Binary.LeftInversible ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_leftInversible

theorem right_inversible : ¬ Binary.RightInversible ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_rightInversible

theorem left_cancellative : ¬ Binary.LeftCancellative ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_leftCancellative

theorem right_cancellative : ¬ Binary.RightCancellative ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_rightCancellative

theorem associative : Binary.Associative ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_associative

theorem commutative : Binary.Commutative ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_commutative

theorem absorbant : Binary.Absorbant ((· * ·) : Padic p → Padic p → Padic p) := by
  use 0
  intro x
  constructor
  · exact mul_zero x
  · exact zero_mul x

theorem idempotent : ¬ Binary.Idempotent ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_idempotent (x := 2) (by norm_num)

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_leftZeropotent

theorem right_zeropotent : ¬ Binary.RightZeropotent ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_rightZeropotent

theorem well_defined : Binary.WellDefined ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_leftUnar

theorem right_unar : ¬ Binary.RightUnar ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_rightUnar

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_leftAutodistributive (x := 2) (by norm_num)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_rightAutodistributive (x := 2) (by norm_num)

theorem uniquely_regular : Binary.UniquelyRegular ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_uniquelyRegular

end binary.padic_rat.mul
