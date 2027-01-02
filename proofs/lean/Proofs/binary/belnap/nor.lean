import Odbas
import Odbas.Symmetries
import Odbas.Terms

/-! (B₄, ⊽) -/

namespace binary.belnap.nor
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Belnap.nor := by decide
theorem closed : Closed Odbas.Belnap.nor := by decide
theorem unital : ¬ Unital Odbas.Belnap.nor := by decide
theorem left_unital : ¬ LeftUnital Odbas.Belnap.nor := by decide
theorem right_unital : ¬ RightUnital Odbas.Belnap.nor := by decide
theorem inversible : ¬ Inversible Odbas.Belnap.nor := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Belnap.nor := by decide
theorem right_inversible : ¬ RightInversible Odbas.Belnap.nor := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Belnap.nor := by decide
theorem inverse_property : ¬ InverseProperty Odbas.Belnap.nor := by decide
theorem regular : ¬ Regular Odbas.Belnap.nor := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Belnap.nor := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Belnap.nor := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Belnap.nor := by decide
theorem associative : ¬ Associative Odbas.Belnap.nor := by decide
theorem flexible : Flexible Odbas.Belnap.nor := by decide
theorem left_involutory : ¬ LeftInvolutory Odbas.Belnap.nor := by decide
theorem semisymmetric : ¬ Semisymmetric Odbas.Belnap.nor := by decide
theorem commutative : Commutative Odbas.Belnap.nor := by decide
theorem centerless : ¬ Centerless Odbas.Belnap.nor := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Belnap.nor := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Belnap.nor := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Belnap.nor := by decide
theorem absorbant : ¬ Absorbant Odbas.Belnap.nor := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Belnap.nor := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Belnap.nor := by decide
theorem idempotent : ¬ Idempotent Odbas.Belnap.nor := by decide
theorem conservative : ¬ Conservative Odbas.Belnap.nor := by decide
theorem left_regular : ¬ LeftRegular Odbas.Belnap.nor := by decide
theorem unipotent : ¬ Unipotent Odbas.Belnap.nor := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Belnap.nor := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Belnap.nor := by decide
theorem left_unar : ¬ LeftUnar Odbas.Belnap.nor := by decide
theorem right_unar : ¬ RightUnar Odbas.Belnap.nor := by decide
theorem left_zero : ¬ LeftZero Odbas.Belnap.nor := by decide
theorem right_zero : ¬ RightZero Odbas.Belnap.nor := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Belnap.nor := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Belnap.nor := by decide
theorem moufang : ¬ Moufang Odbas.Belnap.nor := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Belnap.nor := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Belnap.nor := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Belnap.nor := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Belnap.nor := by decide
theorem medial : ¬ Medial Odbas.Belnap.nor := by decide
theorem jordan_identity : ¬ JordanIdentity Odbas.Belnap.nor := by decide
theorem central : ¬ Central Odbas.Belnap.nor := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Belnap.nor := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Belnap.nor := by decide

theorem rigid : ¬ Binary.Rigid Odbas.Belnap.nor :=
  Symmetries.not_rigid Belnap.conflation (by decide) (by decide) (a := .B) (by decide)

theorem radicable : ¬ Binary.Radicable Odbas.Belnap.nor :=
  fun h => absurd (h .T 2) (by decide)

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Belnap.nor :=
  fun h => absurd (h .T 1 1) (by decide)

theorem functionally_complete : ¬ Binary.FunctionallyComplete Odbas.Belnap.nor :=
  Terms.not_complete_of (z := .B) (b := .T) rfl (by decide)

end binary.belnap.nor
