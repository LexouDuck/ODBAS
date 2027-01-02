import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Terms

/-! (𝔹, ⊬) -/

namespace binary.bool.not_right
open Odbas Odbas.Binary

theorem closed : Closed Odbas.Bool.notRight := by decide
theorem unital : ¬ Unital Odbas.Bool.notRight := by decide
theorem left_unital : ¬ LeftUnital Odbas.Bool.notRight := by decide
theorem right_unital : ¬ RightUnital Odbas.Bool.notRight := by decide
theorem inversible : ¬ Inversible Odbas.Bool.notRight := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Bool.notRight := by decide
theorem right_inversible : ¬ RightInversible Odbas.Bool.notRight := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Bool.notRight := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Bool.notRight := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Bool.notRight := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Bool.notRight := by decide
theorem left_cancellative : LeftCancellative Odbas.Bool.notRight := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Bool.notRight := by decide
theorem associative : ¬ Associative Odbas.Bool.notRight := by decide
theorem flexible : ¬ Flexible Odbas.Bool.notRight := by decide
theorem commutative : ¬ Commutative Odbas.Bool.notRight := by decide
theorem absorbant : ¬ Absorbant Odbas.Bool.notRight := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Bool.notRight := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Bool.notRight := by decide
theorem idempotent : ¬ Idempotent Odbas.Bool.notRight := by decide
theorem unipotent : ¬ Unipotent Odbas.Bool.notRight := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Bool.notRight := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Bool.notRight := by decide
theorem well_defined : WellDefined Odbas.Bool.notRight := by decide
theorem left_unar : ¬ LeftUnar Odbas.Bool.notRight := by decide
theorem right_unar : RightUnar Odbas.Bool.notRight := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Bool.notRight := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Bool.notRight := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Bool.notRight := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Bool.notRight := by decide
theorem left_semimedial : LeftSemimedial Odbas.Bool.notRight := by decide
theorem right_semimedial : RightSemimedial Odbas.Bool.notRight := by decide
theorem medial : Medial Odbas.Bool.notRight := by decide
theorem jordan_identity : ¬ JordanIdentity Odbas.Bool.notRight := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Bool.notRight := by decide
theorem right_divisible : RightDivisible Odbas.Bool.notRight := by decide
theorem left_zero : ¬ LeftZero Odbas.Bool.notRight := by decide
theorem right_zero : ¬ RightZero Odbas.Bool.notRight := by decide
theorem conservative : ¬ Conservative Odbas.Bool.notRight := by decide
theorem central : ¬ Central Odbas.Bool.notRight := by decide
theorem regular : ¬ Regular Odbas.Bool.notRight := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Bool.notRight := by decide
theorem moufang : Moufang Odbas.Bool.notRight := by decide

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Bool.notRight :=
  fun h => absurd (h true 0 1) (by decide)

theorem left_involutory : Binary.LeftInvolutory Odbas.Bool.notRight :=
  by decide

theorem functionally_complete : ¬ Binary.FunctionallyComplete Odbas.Bool.notRight :=
  Terms.not_complete_unary (fun f => f false ≠ f true) (by decide)
    (fun f g hf hg => by
      show Odbas.Bool.notRight (f false) (g false) ≠ Odbas.Bool.notRight (f true) (g true)
      generalize f false = a at *; generalize f true = b at *; generalize g false = c at *; generalize g true = d at *
      revert a b c d; decide) (f := fun _ => true) (by decide)

theorem left_regular : ¬ Binary.LeftRegular Odbas.Bool.notRight :=
  by decide

theorem radicable : Binary.Radicable Odbas.Bool.notRight :=
  fun a n => match n with
  | 0 => ⟨a, rfl⟩
  | n + 1 => ⟨!a, by show (!(!a)) = a; exact Bool.not_not a⟩

theorem rigid : ¬ Binary.Rigid Odbas.Bool.notRight :=
  by decide

end binary.bool.not_right
