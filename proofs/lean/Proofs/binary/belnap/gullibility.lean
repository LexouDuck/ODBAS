import Odbas
import Odbas.Symmetries

/-! (B₄, ⊕) -/

namespace binary.belnap.gullibility
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Belnap.gullibility := by decide
theorem closed : Closed Odbas.Belnap.gullibility := by decide
theorem unital : Unital Odbas.Belnap.gullibility := by decide
theorem left_unital : LeftUnital Odbas.Belnap.gullibility := by decide
theorem right_unital : RightUnital Odbas.Belnap.gullibility := by decide
theorem inversible : ¬ Inversible Odbas.Belnap.gullibility := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Belnap.gullibility := by decide
theorem right_inversible : ¬ RightInversible Odbas.Belnap.gullibility := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Belnap.gullibility := by decide
theorem inverse_property : ¬ InverseProperty Odbas.Belnap.gullibility := by decide
theorem regular : Regular Odbas.Belnap.gullibility := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Belnap.gullibility := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Belnap.gullibility := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Belnap.gullibility := by decide
theorem associative : Associative Odbas.Belnap.gullibility := by decide
theorem flexible : Flexible Odbas.Belnap.gullibility := by decide
theorem left_involutory : ¬ LeftInvolutory Odbas.Belnap.gullibility := by decide
theorem semisymmetric : ¬ Semisymmetric Odbas.Belnap.gullibility := by decide
theorem commutative : Commutative Odbas.Belnap.gullibility := by decide
theorem centerless : ¬ Centerless Odbas.Belnap.gullibility := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Belnap.gullibility := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Belnap.gullibility := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Belnap.gullibility := by decide
theorem absorbant : Absorbant Odbas.Belnap.gullibility := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Belnap.gullibility := by decide
theorem right_absorbant : RightAbsorbant Odbas.Belnap.gullibility := by decide
theorem idempotent : Idempotent Odbas.Belnap.gullibility := by decide
theorem conservative : ¬ Conservative Odbas.Belnap.gullibility := by decide
theorem left_regular : LeftRegular Odbas.Belnap.gullibility := by decide
theorem unipotent : ¬ Unipotent Odbas.Belnap.gullibility := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Belnap.gullibility := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Belnap.gullibility := by decide
theorem left_unar : ¬ LeftUnar Odbas.Belnap.gullibility := by decide
theorem right_unar : ¬ RightUnar Odbas.Belnap.gullibility := by decide
theorem left_zero : ¬ LeftZero Odbas.Belnap.gullibility := by decide
theorem right_zero : ¬ RightZero Odbas.Belnap.gullibility := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Belnap.gullibility := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Belnap.gullibility := by decide
theorem moufang : Moufang Odbas.Belnap.gullibility := by decide
theorem left_alternative : LeftAlternative Odbas.Belnap.gullibility := by decide
theorem right_alternative : RightAlternative Odbas.Belnap.gullibility := by decide
theorem left_semimedial : LeftSemimedial Odbas.Belnap.gullibility := by decide
theorem right_semimedial : RightSemimedial Odbas.Belnap.gullibility := by decide
theorem medial : Medial Odbas.Belnap.gullibility := by decide
theorem jordan_identity : JordanIdentity Odbas.Belnap.gullibility := by decide
theorem central : ¬ Central Odbas.Belnap.gullibility := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Belnap.gullibility := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Belnap.gullibility := by decide

theorem rigid : ¬ Binary.Rigid Odbas.Belnap.gullibility :=
  Symmetries.not_rigid Belnap.not (by decide) (by decide) (a := .T) (by decide)

end binary.belnap.gullibility
