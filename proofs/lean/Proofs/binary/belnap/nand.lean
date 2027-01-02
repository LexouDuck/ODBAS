import Odbas
import Odbas.Symmetries
import Odbas.Terms

/-! (B₄, ⊼) -/

namespace binary.belnap.nand
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Belnap.nand := by decide
theorem closed : Closed Odbas.Belnap.nand := by decide
theorem unital : ¬ Unital Odbas.Belnap.nand := by decide
theorem left_unital : ¬ LeftUnital Odbas.Belnap.nand := by decide
theorem right_unital : ¬ RightUnital Odbas.Belnap.nand := by decide
theorem inversible : ¬ Inversible Odbas.Belnap.nand := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Belnap.nand := by decide
theorem right_inversible : ¬ RightInversible Odbas.Belnap.nand := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Belnap.nand := by decide
theorem inverse_property : ¬ InverseProperty Odbas.Belnap.nand := by decide
theorem regular : ¬ Regular Odbas.Belnap.nand := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Belnap.nand := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Belnap.nand := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Belnap.nand := by decide
theorem associative : ¬ Associative Odbas.Belnap.nand := by decide
theorem flexible : Flexible Odbas.Belnap.nand := by decide
theorem left_involutory : ¬ LeftInvolutory Odbas.Belnap.nand := by decide
theorem semisymmetric : ¬ Semisymmetric Odbas.Belnap.nand := by decide
theorem commutative : Commutative Odbas.Belnap.nand := by decide
theorem centerless : ¬ Centerless Odbas.Belnap.nand := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Belnap.nand := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Belnap.nand := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Belnap.nand := by decide
theorem absorbant : ¬ Absorbant Odbas.Belnap.nand := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Belnap.nand := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Belnap.nand := by decide
theorem idempotent : ¬ Idempotent Odbas.Belnap.nand := by decide
theorem conservative : ¬ Conservative Odbas.Belnap.nand := by decide
theorem left_regular : ¬ LeftRegular Odbas.Belnap.nand := by decide
theorem unipotent : ¬ Unipotent Odbas.Belnap.nand := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Belnap.nand := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Belnap.nand := by decide
theorem left_unar : ¬ LeftUnar Odbas.Belnap.nand := by decide
theorem right_unar : ¬ RightUnar Odbas.Belnap.nand := by decide
theorem left_zero : ¬ LeftZero Odbas.Belnap.nand := by decide
theorem right_zero : ¬ RightZero Odbas.Belnap.nand := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Belnap.nand := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Belnap.nand := by decide
theorem moufang : ¬ Moufang Odbas.Belnap.nand := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Belnap.nand := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Belnap.nand := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Belnap.nand := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Belnap.nand := by decide
theorem medial : ¬ Medial Odbas.Belnap.nand := by decide
theorem jordan_identity : ¬ JordanIdentity Odbas.Belnap.nand := by decide
theorem central : ¬ Central Odbas.Belnap.nand := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Belnap.nand := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Belnap.nand := by decide

theorem rigid : ¬ Binary.Rigid Odbas.Belnap.nand :=
  Symmetries.not_rigid Belnap.conflation (by decide) (by decide) (a := .B) (by decide)

theorem radicable : ¬ Binary.Radicable Odbas.Belnap.nand :=
  fun h => absurd (h .F 2) (by decide)

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Belnap.nand :=
  fun h => absurd (h .T 1 1) (by decide)

theorem functionally_complete : ¬ Binary.FunctionallyComplete Odbas.Belnap.nand :=
  Terms.not_complete_of (z := .B) (b := .T) rfl (by decide)

end binary.belnap.nand
