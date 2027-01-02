import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Terms

/-! (𝔹, ⌿|) -/

namespace binary.bool.not_left
open Odbas Odbas.Binary

theorem closed : Closed Odbas.Bool.notLeft := by decide
theorem unital : ¬ Unital Odbas.Bool.notLeft := by decide
theorem left_unital : ¬ LeftUnital Odbas.Bool.notLeft := by decide
theorem right_unital : ¬ RightUnital Odbas.Bool.notLeft := by decide
theorem inversible : ¬ Inversible Odbas.Bool.notLeft := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Bool.notLeft := by decide
theorem right_inversible : ¬ RightInversible Odbas.Bool.notLeft := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Bool.notLeft := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Bool.notLeft := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Bool.notLeft := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Bool.notLeft := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Bool.notLeft := by decide
theorem right_cancellative : RightCancellative Odbas.Bool.notLeft := by decide
theorem associative : ¬ Associative Odbas.Bool.notLeft := by decide
theorem flexible : ¬ Flexible Odbas.Bool.notLeft := by decide
theorem commutative : ¬ Commutative Odbas.Bool.notLeft := by decide
theorem absorbant : ¬ Absorbant Odbas.Bool.notLeft := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Bool.notLeft := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Bool.notLeft := by decide
theorem idempotent : ¬ Idempotent Odbas.Bool.notLeft := by decide
theorem unipotent : ¬ Unipotent Odbas.Bool.notLeft := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Bool.notLeft := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Bool.notLeft := by decide
theorem well_defined : WellDefined Odbas.Bool.notLeft := by decide
theorem left_unar : LeftUnar Odbas.Bool.notLeft := by decide
theorem right_unar : ¬ RightUnar Odbas.Bool.notLeft := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Bool.notLeft := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Bool.notLeft := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Bool.notLeft := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Bool.notLeft := by decide
theorem left_semimedial : LeftSemimedial Odbas.Bool.notLeft := by decide
theorem right_semimedial : RightSemimedial Odbas.Bool.notLeft := by decide
theorem medial : Medial Odbas.Bool.notLeft := by decide
theorem jordan_identity : ¬ JordanIdentity Odbas.Bool.notLeft := by decide
theorem left_divisible : LeftDivisible Odbas.Bool.notLeft := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Bool.notLeft := by decide
theorem left_zero : ¬ LeftZero Odbas.Bool.notLeft := by decide
theorem right_zero : ¬ RightZero Odbas.Bool.notLeft := by decide
theorem conservative : ¬ Conservative Odbas.Bool.notLeft := by decide
theorem central : ¬ Central Odbas.Bool.notLeft := by decide
theorem regular : Regular Odbas.Bool.notLeft := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Bool.notLeft := by decide
theorem moufang : Moufang Odbas.Bool.notLeft := by decide

theorem uniquely_regular_not_unique : Binary.NotUnique.UniquelyRegular Odbas.Bool.notLeft :=
  by decide

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Bool.notLeft :=
  fun h => absurd (h true 0 1) (by decide)

theorem functionally_complete : ¬ Binary.FunctionallyComplete Odbas.Bool.notLeft :=
  Terms.not_complete_unary (fun f => f false ≠ f true) (by decide)
    (fun f g hf hg => by
      show Odbas.Bool.notLeft (f false) (g false) ≠ Odbas.Bool.notLeft (f true) (g true)
      generalize f false = a at *; generalize f true = b at *; generalize g false = c at *; generalize g true = d at *
      revert a b c d; decide) (f := fun _ => true) (by decide)

theorem left_regular : ¬ Binary.LeftRegular Odbas.Bool.notLeft :=
  by decide

theorem radicable : Binary.Radicable Odbas.Bool.notLeft :=
  fun a n => by
  have all : ∀ n x, Binary.power Odbas.Bool.notLeft x n = if n % 2 = 0 then x else !x := fun n x => by
    induction n with
    | zero => rfl
    | succ n ih =>
      show (!Binary.power Odbas.Bool.notLeft x n) = _
      rw [ih]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact ⟨a, by rw [all, if_pos h]⟩
  · exact ⟨!a, by rw [all, h]; simp⟩

theorem rigid : ¬ Binary.Rigid Odbas.Bool.notLeft :=
  by decide

end binary.bool.not_left
