import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.PairLaws
import Odbas.Symmetries

/-! (RPS, vs) -/

namespace binary.rps.vs
open Odbas Odbas.Binary

theorem closed : Closed Odbas.Hand.vs := by decide
theorem unital : ¬ Unital Odbas.Hand.vs := by decide
theorem left_unital : ¬ LeftUnital Odbas.Hand.vs := by decide
theorem right_unital : ¬ RightUnital Odbas.Hand.vs := by decide
theorem inversible : ¬ Inversible Odbas.Hand.vs := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Hand.vs := by decide
theorem right_inversible : ¬ RightInversible Odbas.Hand.vs := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Hand.vs := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Hand.vs := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Hand.vs := by decide
theorem associative : ¬ Associative Odbas.Hand.vs := by decide
theorem flexible : Flexible Odbas.Hand.vs := by decide
theorem commutative : Commutative Odbas.Hand.vs := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Hand.vs := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Hand.vs := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Hand.vs := by decide
theorem absorbant : ¬ Absorbant Odbas.Hand.vs := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Hand.vs := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Hand.vs := by decide
theorem idempotent : Idempotent Odbas.Hand.vs := by decide
theorem conservative : Conservative Odbas.Hand.vs := by decide
theorem unipotent : ¬ Unipotent Odbas.Hand.vs := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Hand.vs := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Hand.vs := by decide
theorem well_defined : WellDefined Odbas.Hand.vs := by decide
theorem left_unar : ¬ LeftUnar Odbas.Hand.vs := by decide
theorem right_unar : ¬ RightUnar Odbas.Hand.vs := by decide
theorem left_zero : ¬ LeftZero Odbas.Hand.vs := by decide
theorem right_zero : ¬ RightZero Odbas.Hand.vs := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Hand.vs := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Hand.vs := by decide
theorem left_alternative : LeftAlternative Odbas.Hand.vs := by decide
theorem right_alternative : RightAlternative Odbas.Hand.vs := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Hand.vs := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Hand.vs := by decide
theorem medial : ¬ Medial Odbas.Hand.vs := by decide
theorem jordan_identity : JordanIdentity Odbas.Hand.vs := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Hand.vs := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Hand.vs := by decide
theorem central : ¬ Central Odbas.Hand.vs := by decide
theorem regular : Regular Odbas.Hand.vs := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Hand.vs := by decide
theorem moufang : ¬ Moufang Odbas.Hand.vs := by decide

-- Not proved here, though the rules may settle it: periodic

theorem diassociative : Binary.Diassociative Odbas.Hand.vs :=
  PairLaws.commutative (by decide) (by decide) (by decide)

theorem left_regular : Binary.LeftRegular Odbas.Hand.vs :=
  by decide

theorem rigid : ¬ Binary.Rigid Odbas.Hand.vs :=
  Symmetries.not_rigid_pair (fun x => match x with | .rock => .paper | .paper => .scissors | .scissors => .rock)
    (fun x => match x with | .rock => .scissors | .paper => .rock | .scissors => .paper) (by decide) (by decide) (by decide) (a := .rock) (by decide)

end binary.rps.vs
