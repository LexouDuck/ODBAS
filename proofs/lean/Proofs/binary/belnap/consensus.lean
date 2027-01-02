import Odbas
import Odbas.Symmetries

/-! (B₄, ⊗) -/

namespace binary.belnap.consensus
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Belnap.consensus := by decide
theorem closed : Closed Odbas.Belnap.consensus := by decide
theorem unital : Unital Odbas.Belnap.consensus := by decide
theorem left_unital : LeftUnital Odbas.Belnap.consensus := by decide
theorem right_unital : RightUnital Odbas.Belnap.consensus := by decide
theorem inversible : ¬ Inversible Odbas.Belnap.consensus := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Belnap.consensus := by decide
theorem right_inversible : ¬ RightInversible Odbas.Belnap.consensus := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Belnap.consensus := by decide
theorem inverse_property : ¬ InverseProperty Odbas.Belnap.consensus := by decide
theorem regular : Regular Odbas.Belnap.consensus := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Belnap.consensus := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Belnap.consensus := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Belnap.consensus := by decide
theorem associative : Associative Odbas.Belnap.consensus := by decide
theorem flexible : Flexible Odbas.Belnap.consensus := by decide
theorem left_involutory : ¬ LeftInvolutory Odbas.Belnap.consensus := by decide
theorem semisymmetric : ¬ Semisymmetric Odbas.Belnap.consensus := by decide
theorem commutative : Commutative Odbas.Belnap.consensus := by decide
theorem centerless : ¬ Centerless Odbas.Belnap.consensus := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Belnap.consensus := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Belnap.consensus := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Belnap.consensus := by decide
theorem absorbant : Absorbant Odbas.Belnap.consensus := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Belnap.consensus := by decide
theorem right_absorbant : RightAbsorbant Odbas.Belnap.consensus := by decide
theorem idempotent : Idempotent Odbas.Belnap.consensus := by decide
theorem conservative : ¬ Conservative Odbas.Belnap.consensus := by decide
theorem left_regular : LeftRegular Odbas.Belnap.consensus := by decide
theorem unipotent : ¬ Unipotent Odbas.Belnap.consensus := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Belnap.consensus := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Belnap.consensus := by decide
theorem left_unar : ¬ LeftUnar Odbas.Belnap.consensus := by decide
theorem right_unar : ¬ RightUnar Odbas.Belnap.consensus := by decide
theorem left_zero : ¬ LeftZero Odbas.Belnap.consensus := by decide
theorem right_zero : ¬ RightZero Odbas.Belnap.consensus := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Belnap.consensus := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Belnap.consensus := by decide
theorem moufang : Moufang Odbas.Belnap.consensus := by decide
theorem left_alternative : LeftAlternative Odbas.Belnap.consensus := by decide
theorem right_alternative : RightAlternative Odbas.Belnap.consensus := by decide
theorem left_semimedial : LeftSemimedial Odbas.Belnap.consensus := by decide
theorem right_semimedial : RightSemimedial Odbas.Belnap.consensus := by decide
theorem medial : Medial Odbas.Belnap.consensus := by decide
theorem jordan_identity : JordanIdentity Odbas.Belnap.consensus := by decide
theorem central : ¬ Central Odbas.Belnap.consensus := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Belnap.consensus := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Belnap.consensus := by decide

theorem rigid : ¬ Binary.Rigid Odbas.Belnap.consensus :=
  Symmetries.not_rigid Belnap.not (by decide) (by decide) (a := .T) (by decide)

end binary.belnap.consensus
