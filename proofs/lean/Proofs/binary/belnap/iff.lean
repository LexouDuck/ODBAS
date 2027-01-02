import Mathlib.Data.Nat.Init
import Odbas
import Odbas.Symmetries

/-! (B₄, ⇔) -/

namespace binary.belnap.iff
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Belnap.iff := by decide
theorem closed : Closed Odbas.Belnap.iff := by decide
theorem unital : Unital Odbas.Belnap.iff := by decide
theorem left_unital : LeftUnital Odbas.Belnap.iff := by decide
theorem right_unital : RightUnital Odbas.Belnap.iff := by decide
theorem inversible : Inversible Odbas.Belnap.iff := by decide
theorem left_inversible : LeftInversible Odbas.Belnap.iff := by decide
theorem right_inversible : RightInversible Odbas.Belnap.iff := by decide
theorem weakly_inversible : WeaklyInversible Odbas.Belnap.iff := by decide
theorem inverse_property : ¬ InverseProperty Odbas.Belnap.iff := by decide
theorem regular : Regular Odbas.Belnap.iff := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Belnap.iff := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Belnap.iff := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Belnap.iff := by decide
theorem associative : ¬ Associative Odbas.Belnap.iff := by decide
theorem flexible : Flexible Odbas.Belnap.iff := by decide
theorem left_involutory : ¬ LeftInvolutory Odbas.Belnap.iff := by decide
theorem semisymmetric : ¬ Semisymmetric Odbas.Belnap.iff := by decide
theorem commutative : Commutative Odbas.Belnap.iff := by decide
theorem centerless : ¬ Centerless Odbas.Belnap.iff := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Belnap.iff := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Belnap.iff := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Belnap.iff := by decide
theorem absorbant : ¬ Absorbant Odbas.Belnap.iff := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Belnap.iff := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Belnap.iff := by decide
theorem idempotent : ¬ Idempotent Odbas.Belnap.iff := by decide
theorem conservative : ¬ Conservative Odbas.Belnap.iff := by decide
theorem left_regular : ¬ LeftRegular Odbas.Belnap.iff := by decide
theorem unipotent : ¬ Unipotent Odbas.Belnap.iff := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Belnap.iff := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Belnap.iff := by decide
theorem left_unar : ¬ LeftUnar Odbas.Belnap.iff := by decide
theorem right_unar : ¬ RightUnar Odbas.Belnap.iff := by decide
theorem left_zero : ¬ LeftZero Odbas.Belnap.iff := by decide
theorem right_zero : ¬ RightZero Odbas.Belnap.iff := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Belnap.iff := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Belnap.iff := by decide
theorem moufang : ¬ Moufang Odbas.Belnap.iff := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Belnap.iff := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Belnap.iff := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Belnap.iff := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Belnap.iff := by decide
theorem medial : ¬ Medial Odbas.Belnap.iff := by decide
theorem jordan_identity : JordanIdentity Odbas.Belnap.iff := by decide
theorem central : ¬ Central Odbas.Belnap.iff := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Belnap.iff := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Belnap.iff := by decide

theorem rigid : ¬ Binary.Rigid Odbas.Belnap.iff :=
  Symmetries.not_rigid Belnap.conflation (by decide) (by decide) (a := .B) (by decide)

theorem radicable : ¬ Binary.Radicable Odbas.Belnap.iff :=
  fun h => absurd (h .F 1) (by decide)

theorem torsion_free : ¬ Binary.TorsionFree Odbas.Belnap.iff :=
  by
  rintro ⟨e, n, h⟩
  cases e <;> first
    | exact absurd (n .T).1 (by decide)
    | exact absurd (n .F).1 (by decide)
    | exact absurd (h .F 1) (by decide)
    | exact absurd (h .T 1) (by decide)

theorem periodic : ¬ Binary.Periodic Odbas.Belnap.iff :=
  by
  rintro ⟨e, n, h⟩
  have all : ∀ k, Binary.power Odbas.Belnap.iff .B k = .B := fun k => by
    induction k with
    | zero => rfl
    | succ k i => show Odbas.Belnap.iff (Binary.power Odbas.Belnap.iff .B k) .B = _; rw [i]; rfl
  obtain ⟨k, p⟩ := h .B
  have p := (all k).symm.trans p
  subst p; exact absurd (n .T).1 (by decide)

theorem power_associative : Binary.PowerAssociative Odbas.Belnap.iff :=
  fun a => by
  have two : ∀ k, Binary.power Odbas.Belnap.iff a (k + 2) = Binary.power Odbas.Belnap.iff a k := fun k => by
    induction k with
    | zero => cases a <;> decide
    | succ k i => exact congrArg (Odbas.Belnap.iff · a) i
  have all : ∀ m n, Odbas.Belnap.iff (Binary.power Odbas.Belnap.iff a m) (Binary.power Odbas.Belnap.iff a n) = Binary.power Odbas.Belnap.iff a (m + n + 1) := by
    intro m
    induction m using Nat.twoStepInduction with
    | more m i _ => intro n; rw [two m, show m + 2 + n + 1 = m + n + 1 + 2 by omega, two]; exact i n
    | _ =>
      intro n
      induction n using Nat.twoStepInduction with
      | more n i _ => rw [two n]; exact i.trans (two _).symm
      | _ => cases a <;> decide
  exact all

end binary.belnap.iff
