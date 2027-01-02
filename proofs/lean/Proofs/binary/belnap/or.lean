import Odbas
import Odbas.Symmetries

/-! (B₄, ∨) -/

namespace binary.belnap.or
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Belnap.or := by decide
theorem closed : Closed Odbas.Belnap.or := by decide
theorem unital : Unital Odbas.Belnap.or := by decide
theorem left_unital : LeftUnital Odbas.Belnap.or := by decide
theorem right_unital : RightUnital Odbas.Belnap.or := by decide
theorem inversible : ¬ Inversible Odbas.Belnap.or := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Belnap.or := by decide
theorem right_inversible : ¬ RightInversible Odbas.Belnap.or := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Belnap.or := by decide
theorem inverse_property : ¬ InverseProperty Odbas.Belnap.or := by decide
theorem regular : Regular Odbas.Belnap.or := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Belnap.or := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Belnap.or := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Belnap.or := by decide
theorem associative : Associative Odbas.Belnap.or := by decide
theorem flexible : Flexible Odbas.Belnap.or := by decide
theorem left_involutory : ¬ LeftInvolutory Odbas.Belnap.or := by decide
theorem semisymmetric : ¬ Semisymmetric Odbas.Belnap.or := by decide
theorem commutative : Commutative Odbas.Belnap.or := by decide
theorem centerless : ¬ Centerless Odbas.Belnap.or := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Belnap.or := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Belnap.or := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Belnap.or := by decide
theorem absorbant : Absorbant Odbas.Belnap.or := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Belnap.or := by decide
theorem right_absorbant : RightAbsorbant Odbas.Belnap.or := by decide
theorem idempotent : Idempotent Odbas.Belnap.or := by decide
theorem conservative : ¬ Conservative Odbas.Belnap.or := by decide
theorem left_regular : LeftRegular Odbas.Belnap.or := by decide
theorem unipotent : ¬ Unipotent Odbas.Belnap.or := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Belnap.or := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Belnap.or := by decide
theorem left_unar : ¬ LeftUnar Odbas.Belnap.or := by decide
theorem right_unar : ¬ RightUnar Odbas.Belnap.or := by decide
theorem left_zero : ¬ LeftZero Odbas.Belnap.or := by decide
theorem right_zero : ¬ RightZero Odbas.Belnap.or := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Belnap.or := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Belnap.or := by decide
theorem moufang : Moufang Odbas.Belnap.or := by decide
theorem left_alternative : LeftAlternative Odbas.Belnap.or := by decide
theorem right_alternative : RightAlternative Odbas.Belnap.or := by decide
theorem left_semimedial : LeftSemimedial Odbas.Belnap.or := by decide
theorem right_semimedial : RightSemimedial Odbas.Belnap.or := by decide
theorem medial : Medial Odbas.Belnap.or := by decide
theorem jordan_identity : JordanIdentity Odbas.Belnap.or := by decide
theorem central : ¬ Central Odbas.Belnap.or := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Belnap.or := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Belnap.or := by decide

theorem rigid : ¬ Binary.Rigid Odbas.Belnap.or :=
  Symmetries.not_rigid Belnap.conflation (by decide) (by decide) (a := .B) (by decide)

end binary.belnap.or
