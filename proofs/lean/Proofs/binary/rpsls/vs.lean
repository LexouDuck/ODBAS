import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.PairLaws
import Odbas.Symmetries

/-! (RPSLS, vs) -/

namespace binary.rpsls.vs
open Odbas Odbas.Binary

theorem closed : Closed Odbas.Hand5.vs := by decide
theorem unital : ¬ Unital Odbas.Hand5.vs := by decide
theorem left_unital : ¬ LeftUnital Odbas.Hand5.vs := by decide
theorem right_unital : ¬ RightUnital Odbas.Hand5.vs := by decide
theorem inversible : ¬ Inversible Odbas.Hand5.vs := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Hand5.vs := by decide
theorem right_inversible : ¬ RightInversible Odbas.Hand5.vs := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Hand5.vs := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Hand5.vs := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Hand5.vs := by decide
theorem associative : ¬ Associative Odbas.Hand5.vs := by decide
theorem flexible : Flexible Odbas.Hand5.vs := by decide
theorem commutative : Commutative Odbas.Hand5.vs := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Hand5.vs := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Hand5.vs := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Hand5.vs := by decide
theorem absorbant : ¬ Absorbant Odbas.Hand5.vs := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Hand5.vs := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Hand5.vs := by decide
theorem idempotent : Idempotent Odbas.Hand5.vs := by decide
theorem conservative : Conservative Odbas.Hand5.vs := by decide
theorem unipotent : ¬ Unipotent Odbas.Hand5.vs := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Hand5.vs := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Hand5.vs := by decide
theorem well_defined : WellDefined Odbas.Hand5.vs := by decide
theorem left_unar : ¬ LeftUnar Odbas.Hand5.vs := by decide
theorem right_unar : ¬ RightUnar Odbas.Hand5.vs := by decide
theorem left_zero : ¬ LeftZero Odbas.Hand5.vs := by decide
theorem right_zero : ¬ RightZero Odbas.Hand5.vs := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Hand5.vs := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Hand5.vs := by decide
theorem left_alternative : LeftAlternative Odbas.Hand5.vs := by decide
theorem right_alternative : RightAlternative Odbas.Hand5.vs := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Hand5.vs := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Hand5.vs := by decide
theorem medial : ¬ Medial Odbas.Hand5.vs := by decide
theorem jordan_identity : JordanIdentity Odbas.Hand5.vs := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Hand5.vs := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Hand5.vs := by decide
theorem central : ¬ Central Odbas.Hand5.vs := by decide
theorem regular : Regular Odbas.Hand5.vs := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Hand5.vs := by decide
theorem moufang : ¬ Moufang Odbas.Hand5.vs := by decide

-- Not proved here, though the rules may settle it: periodic

theorem diassociative : Binary.Diassociative Odbas.Hand5.vs :=
  PairLaws.commutative (by decide) (by decide) (by decide)

theorem left_regular : Binary.LeftRegular Odbas.Hand5.vs :=
  by decide

theorem rigid : ¬ Binary.Rigid Odbas.Hand5.vs :=
  Symmetries.not_rigid_pair (fun x => match x with | .rock => .paper | .paper => .scissors | .scissors => .Spock | .Spock => .lizard | .lizard => .rock)
    (fun x => match x with | .rock => .lizard | .paper => .rock | .scissors => .paper | .Spock => .scissors | .lizard => .Spock) (by decide) (by decide) (by decide) (a := .rock) (by decide)

end binary.rpsls.vs
