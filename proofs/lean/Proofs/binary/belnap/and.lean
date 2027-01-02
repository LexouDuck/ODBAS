import Odbas
import Odbas.Symmetries

/-! (B₄, ∧) -/

namespace binary.belnap.and
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Belnap.and := by decide
theorem closed : Closed Odbas.Belnap.and := by decide
theorem unital : Unital Odbas.Belnap.and := by decide
theorem left_unital : LeftUnital Odbas.Belnap.and := by decide
theorem right_unital : RightUnital Odbas.Belnap.and := by decide
theorem inversible : ¬ Inversible Odbas.Belnap.and := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Belnap.and := by decide
theorem right_inversible : ¬ RightInversible Odbas.Belnap.and := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Belnap.and := by decide
theorem inverse_property : ¬ InverseProperty Odbas.Belnap.and := by decide
theorem regular : Regular Odbas.Belnap.and := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Belnap.and := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Belnap.and := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Belnap.and := by decide
theorem associative : Associative Odbas.Belnap.and := by decide
theorem flexible : Flexible Odbas.Belnap.and := by decide
theorem left_involutory : ¬ LeftInvolutory Odbas.Belnap.and := by decide
theorem semisymmetric : ¬ Semisymmetric Odbas.Belnap.and := by decide
theorem commutative : Commutative Odbas.Belnap.and := by decide
theorem centerless : ¬ Centerless Odbas.Belnap.and := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Belnap.and := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Belnap.and := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Belnap.and := by decide
theorem absorbant : Absorbant Odbas.Belnap.and := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Belnap.and := by decide
theorem right_absorbant : RightAbsorbant Odbas.Belnap.and := by decide
theorem idempotent : Idempotent Odbas.Belnap.and := by decide
theorem conservative : ¬ Conservative Odbas.Belnap.and := by decide
theorem left_regular : LeftRegular Odbas.Belnap.and := by decide
theorem unipotent : ¬ Unipotent Odbas.Belnap.and := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Belnap.and := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Belnap.and := by decide
theorem left_unar : ¬ LeftUnar Odbas.Belnap.and := by decide
theorem right_unar : ¬ RightUnar Odbas.Belnap.and := by decide
theorem left_zero : ¬ LeftZero Odbas.Belnap.and := by decide
theorem right_zero : ¬ RightZero Odbas.Belnap.and := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Belnap.and := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Belnap.and := by decide
theorem moufang : Moufang Odbas.Belnap.and := by decide
theorem left_alternative : LeftAlternative Odbas.Belnap.and := by decide
theorem right_alternative : RightAlternative Odbas.Belnap.and := by decide
theorem left_semimedial : LeftSemimedial Odbas.Belnap.and := by decide
theorem right_semimedial : RightSemimedial Odbas.Belnap.and := by decide
theorem medial : Medial Odbas.Belnap.and := by decide
theorem jordan_identity : JordanIdentity Odbas.Belnap.and := by decide
theorem central : ¬ Central Odbas.Belnap.and := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Belnap.and := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Belnap.and := by decide

theorem rigid : ¬ Binary.Rigid Odbas.Belnap.and :=
  Symmetries.not_rigid Belnap.conflation (by decide) (by decide) (a := .B) (by decide)

end binary.belnap.and
