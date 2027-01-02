import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (ℕ, min) -/

namespace binary.nat.min
open Odbas Odbas.Binary

theorem closed : Closed Nat.min := by intros; grind
theorem left_cancellative : ¬ LeftCancellative Nat.min := fun h => absurd (h 0 0 1) (by decide)
theorem right_cancellative : ¬ RightCancellative Nat.min := fun h => absurd (h 0 0 1) (by decide)
theorem associative : Associative Nat.min := by intros; grind
theorem flexible : Flexible Nat.min := by intros; grind
theorem commutative : Commutative Nat.min := by intros; grind
theorem idempotent : Idempotent Nat.min := by intros; grind
theorem unipotent : ¬ Unipotent Nat.min := fun h => absurd (h 0 1) (by decide)
theorem left_zeropotent : ¬ LeftZeropotent Nat.min := fun h => absurd (h 1 0) (by decide)
theorem right_zeropotent : ¬ RightZeropotent Nat.min := fun h => absurd (h 1 0) (by decide)
theorem well_defined : WellDefined Nat.min := by intros; grind
theorem left_unar : ¬ LeftUnar Nat.min := fun h => absurd (h 1 0 1) (by decide)
theorem right_unar : ¬ RightUnar Nat.min := fun h => absurd (h 1 0 1) (by decide)
theorem left_autodistributive : LeftAutodistributive Nat.min := by intros; grind
theorem right_autodistributive : RightAutodistributive Nat.min := by intros; grind
theorem left_alternative : LeftAlternative Nat.min := by intros; grind
theorem right_alternative : RightAlternative Nat.min := by intros; grind
theorem left_semimedial : LeftSemimedial Nat.min := by intros; grind
theorem right_semimedial : RightSemimedial Nat.min := by intros; grind
theorem medial : Medial Nat.min := by intros; grind
theorem jordan_identity : JordanIdentity Nat.min := by intros; grind

theorem left_unital : ¬ LeftUnital Nat.min :=
  fun ⟨e, h, _⟩ => by have : min e (e + 1) = e + 1 := h (e + 1); omega

theorem weakly_inversible : ¬ WeaklyInversible Nat.min := by
  intro ⟨e, n, _⟩
  cases n with
  | inl n => have : min e (e + 1) = e + 1 := n (e + 1); omega
  | inr n => have : min (e + 1) e = e + 1 := n (e + 1); omega

theorem absorbant : Absorbant Nat.min := ⟨0, fun a => ⟨Nat.min_zero a, Nat.zero_min a⟩⟩

theorem left_divisible : ¬ LeftDivisible Nat.min :=
  fun h => have ⟨x, hx, _⟩ := h 0 1; absurd ((Nat.min_zero x).symm.trans hx) Nat.zero_ne_one
theorem left_zero : ¬ LeftZero Nat.min := fun h => absurd (h 1 0) (by decide)
theorem right_zero : ¬ RightZero Nat.min := fun h => absurd (h 0 1) (by decide)
theorem conservative : Conservative Nat.min := by intros; grind
theorem central : ¬ Central Nat.min := fun h => absurd (h 0 1 0) (by decide)
theorem moufang : Moufang Nat.min := by intros; grind

-- Not proved here, though the rules may settle it: unital, right-unital, inversible, right-inversible, left-absorbant, right-absorbant, right-divisible

theorem rigid : Binary.Rigid Nat.min :=
  Symmetries.rigid_min

end binary.nat.min
