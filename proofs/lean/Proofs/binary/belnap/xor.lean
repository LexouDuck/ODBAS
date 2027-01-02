import Mathlib.Data.Nat.Init
import Odbas
import Odbas.Symmetries

/-! (B₄, ⊻) -/

namespace binary.belnap.xor
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Belnap.xor := by decide
theorem closed : Closed Odbas.Belnap.xor := by decide
theorem unital : Unital Odbas.Belnap.xor := by decide
theorem left_unital : LeftUnital Odbas.Belnap.xor := by decide
theorem right_unital : RightUnital Odbas.Belnap.xor := by decide
theorem inversible : Inversible Odbas.Belnap.xor := by decide
theorem left_inversible : LeftInversible Odbas.Belnap.xor := by decide
theorem right_inversible : RightInversible Odbas.Belnap.xor := by decide
theorem weakly_inversible : WeaklyInversible Odbas.Belnap.xor := by decide
theorem inverse_property : ¬ InverseProperty Odbas.Belnap.xor := by decide
theorem regular : Regular Odbas.Belnap.xor := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Belnap.xor := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Belnap.xor := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Belnap.xor := by decide
theorem associative : ¬ Associative Odbas.Belnap.xor := by decide
theorem flexible : Flexible Odbas.Belnap.xor := by decide
theorem left_involutory : ¬ LeftInvolutory Odbas.Belnap.xor := by decide
theorem semisymmetric : ¬ Semisymmetric Odbas.Belnap.xor := by decide
theorem commutative : Commutative Odbas.Belnap.xor := by decide
theorem centerless : ¬ Centerless Odbas.Belnap.xor := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Belnap.xor := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Belnap.xor := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Belnap.xor := by decide
theorem absorbant : ¬ Absorbant Odbas.Belnap.xor := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Belnap.xor := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Belnap.xor := by decide
theorem idempotent : ¬ Idempotent Odbas.Belnap.xor := by decide
theorem conservative : ¬ Conservative Odbas.Belnap.xor := by decide
theorem left_regular : ¬ LeftRegular Odbas.Belnap.xor := by decide
theorem unipotent : ¬ Unipotent Odbas.Belnap.xor := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Belnap.xor := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Belnap.xor := by decide
theorem left_unar : ¬ LeftUnar Odbas.Belnap.xor := by decide
theorem right_unar : ¬ RightUnar Odbas.Belnap.xor := by decide
theorem left_zero : ¬ LeftZero Odbas.Belnap.xor := by decide
theorem right_zero : ¬ RightZero Odbas.Belnap.xor := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Belnap.xor := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Belnap.xor := by decide
theorem moufang : ¬ Moufang Odbas.Belnap.xor := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Belnap.xor := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Belnap.xor := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Belnap.xor := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Belnap.xor := by decide
theorem medial : ¬ Medial Odbas.Belnap.xor := by decide
theorem jordan_identity : JordanIdentity Odbas.Belnap.xor := by decide
theorem central : ¬ Central Odbas.Belnap.xor := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Belnap.xor := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Belnap.xor := by decide

theorem rigid : ¬ Binary.Rigid Odbas.Belnap.xor :=
  Symmetries.not_rigid Belnap.conflation (by decide) (by decide) (a := .B) (by decide)

theorem radicable : ¬ Binary.Radicable Odbas.Belnap.xor :=
  fun h => absurd (h .T 1) (by decide)

theorem torsion_free : ¬ Binary.TorsionFree Odbas.Belnap.xor :=
  by
  rintro ⟨e, n, h⟩
  cases e <;> first
    | exact absurd (n .T).1 (by decide)
    | exact absurd (n .F).1 (by decide)
    | exact absurd (h .F 1) (by decide)
    | exact absurd (h .T 1) (by decide)

theorem periodic : ¬ Binary.Periodic Odbas.Belnap.xor :=
  by
  rintro ⟨e, n, h⟩
  have all : ∀ k, Binary.power Odbas.Belnap.xor .B k = .B := fun k => by
    induction k with
    | zero => rfl
    | succ k i => show Odbas.Belnap.xor (Binary.power Odbas.Belnap.xor .B k) .B = _; rw [i]; rfl
  obtain ⟨k, p⟩ := h .B
  have p := (all k).symm.trans p
  subst p; exact absurd (n .T).1 (by decide)

theorem power_associative : Binary.PowerAssociative Odbas.Belnap.xor :=
  fun a => by
  have two : ∀ k, Binary.power Odbas.Belnap.xor a (k + 2) = Binary.power Odbas.Belnap.xor a k := fun k => by
    induction k with
    | zero => cases a <;> decide
    | succ k i => exact congrArg (Odbas.Belnap.xor · a) i
  have all : ∀ m n, Odbas.Belnap.xor (Binary.power Odbas.Belnap.xor a m) (Binary.power Odbas.Belnap.xor a n) = Binary.power Odbas.Belnap.xor a (m + n + 1) := by
    intro m
    induction m using Nat.twoStepInduction with
    | more m i _ => intro n; rw [two m, show m + 2 + n + 1 = m + n + 1 + 2 by omega, two]; exact i n
    | _ =>
      intro n
      induction n using Nat.twoStepInduction with
      | more n i _ => rw [two n]; exact i.trans (two _).symm
      | _ => cases a <;> decide
  exact all

end binary.belnap.xor
