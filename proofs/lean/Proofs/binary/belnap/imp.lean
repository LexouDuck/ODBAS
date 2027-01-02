import Odbas
import Odbas.Symmetries

/-! (B₄, ⇒) -/

namespace binary.belnap.imp
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Belnap.imp := by decide
theorem closed : Closed Odbas.Belnap.imp := by decide
theorem unital : ¬ Unital Odbas.Belnap.imp := by decide
theorem left_unital : LeftUnital Odbas.Belnap.imp := by decide
theorem right_unital : ¬ RightUnital Odbas.Belnap.imp := by decide
theorem inversible : ¬ Inversible Odbas.Belnap.imp := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Belnap.imp := by decide
theorem right_inversible : ¬ RightInversible Odbas.Belnap.imp := by decide
theorem weakly_inversible : WeaklyInversible Odbas.Belnap.imp := by decide
theorem inverse_property : ¬ InverseProperty Odbas.Belnap.imp := by decide
theorem regular : Regular Odbas.Belnap.imp := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Belnap.imp := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Belnap.imp := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Belnap.imp := by decide
theorem associative : ¬ Associative Odbas.Belnap.imp := by decide
theorem flexible : ¬ Flexible Odbas.Belnap.imp := by decide
theorem left_involutory : ¬ LeftInvolutory Odbas.Belnap.imp := by decide
theorem semisymmetric : ¬ Semisymmetric Odbas.Belnap.imp := by decide
theorem commutative : ¬ Commutative Odbas.Belnap.imp := by decide
theorem centerless : ¬ Centerless Odbas.Belnap.imp := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Belnap.imp := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Belnap.imp := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Belnap.imp := by decide
theorem absorbant : ¬ Absorbant Odbas.Belnap.imp := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Belnap.imp := by decide
theorem right_absorbant : RightAbsorbant Odbas.Belnap.imp := by decide
theorem idempotent : ¬ Idempotent Odbas.Belnap.imp := by decide
theorem conservative : ¬ Conservative Odbas.Belnap.imp := by decide
theorem left_regular : ¬ LeftRegular Odbas.Belnap.imp := by decide
theorem unipotent : ¬ Unipotent Odbas.Belnap.imp := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Belnap.imp := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Belnap.imp := by decide
theorem left_unar : ¬ LeftUnar Odbas.Belnap.imp := by decide
theorem right_unar : ¬ RightUnar Odbas.Belnap.imp := by decide
theorem left_zero : ¬ LeftZero Odbas.Belnap.imp := by decide
theorem right_zero : ¬ RightZero Odbas.Belnap.imp := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Belnap.imp := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Belnap.imp := by decide
theorem moufang : ¬ Moufang Odbas.Belnap.imp := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Belnap.imp := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Belnap.imp := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Belnap.imp := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Belnap.imp := by decide
theorem medial : ¬ Medial Odbas.Belnap.imp := by decide
theorem jordan_identity : ¬ JordanIdentity Odbas.Belnap.imp := by decide
theorem central : ¬ Central Odbas.Belnap.imp := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Belnap.imp := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Belnap.imp := by decide

theorem rigid : ¬ Binary.Rigid Odbas.Belnap.imp :=
  Symmetries.not_rigid Belnap.conflation (by decide) (by decide) (a := .B) (by decide)

theorem radicable : ¬ Binary.Radicable Odbas.Belnap.imp :=
  fun h => absurd (h .F 1) (by decide)

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Belnap.imp :=
  fun h => absurd (h .F 0 1) (by decide)

end binary.belnap.imp
