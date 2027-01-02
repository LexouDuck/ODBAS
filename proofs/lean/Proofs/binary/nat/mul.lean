import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Generic
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries

/-! (ℕ, ×) -/

namespace binary.nat.mul
open Odbas Odbas.Binary

theorem closed : Closed Nat.mul := by intros; grind
theorem left_cancellative : ¬ LeftCancellative Nat.mul := fun h => absurd (h 0 0 1) (by decide)
theorem right_cancellative : ¬ RightCancellative Nat.mul := fun h => absurd (h 0 0 1) (by decide)
theorem associative : Associative Nat.mul := by intros; grind
theorem flexible : Flexible Nat.mul := by intros; grind
theorem commutative : Commutative Nat.mul := by intros; grind
theorem idempotent : ¬ Idempotent Nat.mul := fun h => absurd (h 2) (by decide)
theorem unipotent : ¬ Unipotent Nat.mul := fun h => absurd (h 0 1) (by decide)
theorem left_zeropotent : ¬ LeftZeropotent Nat.mul := fun h => absurd (h 1 0) (by decide)
theorem right_zeropotent : ¬ RightZeropotent Nat.mul := fun h => absurd (h 1 0) (by decide)
theorem well_defined : WellDefined Nat.mul := by intros; grind
theorem left_unar : ¬ LeftUnar Nat.mul := fun h => absurd (h 1 0 1) (by decide)
theorem right_unar : ¬ RightUnar Nat.mul := fun h => absurd (h 1 0 1) (by decide)
theorem left_autodistributive : ¬ LeftAutodistributive Nat.mul :=
  fun h => absurd (h 2 1 1) (by decide)
theorem right_autodistributive : ¬ RightAutodistributive Nat.mul :=
  fun h => absurd (h 2 1 1) (by decide)
theorem left_alternative : LeftAlternative Nat.mul := by intros; grind
theorem right_alternative : RightAlternative Nat.mul := by intros; grind
theorem left_semimedial : LeftSemimedial Nat.mul := by intros; grind
theorem right_semimedial : RightSemimedial Nat.mul := by intros; grind
theorem medial : Medial Nat.mul := by intros; grind
theorem jordan_identity : JordanIdentity Nat.mul := by intros; grind

theorem right_cancellative_except : Binary.Except.RightCancellative Nat.mul 0 :=
  fun _ _ _ h _ _ e =>
  Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h) e

theorem left_cancellative_except : Binary.Except.LeftCancellative Nat.mul 0 :=
  fun _ _ _ h _ _ e =>
  Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h) e

theorem unital : Unital Nat.mul :=
  ⟨1, fun a => ⟨Nat.mul_one a, Nat.one_mul a⟩, fun y h => (Nat.mul_one y).symm.trans (h 1).2⟩

theorem left_inversible : ¬ LeftInversible Nat.mul := by
  intro ⟨e, n, h⟩
  have ⟨b, hb⟩ := h 0
  have e0 : 0 = e := hb
  exact absurd ((congrArg (Nat.mul 1) e0).trans (n 1).1) (by decide)

theorem absorbant : Absorbant Nat.mul := ⟨0, fun a => ⟨Nat.mul_zero a, Nat.zero_mul a⟩⟩

theorem left_divisible : ¬ LeftDivisible Nat.mul :=
  fun h => have ⟨_, hx, _⟩ := h 0 1; absurd hx Nat.zero_ne_one
theorem left_zero : ¬ LeftZero Nat.mul := fun h => absurd (h 1 0) (by decide)
theorem right_zero : ¬ RightZero Nat.mul := fun h => absurd (h 0 1) (by decide)
theorem conservative : ¬ Conservative Nat.mul := fun h => absurd (h 2 2) (by decide)

theorem regular : ¬ Binary.Regular Nat.mul := fun h => by
  have ⟨x, hx⟩ := h 2
  have : 2 * x * 2 = 2 := hx
  omega

theorem central : ¬ Binary.Central Nat.mul := fun h => absurd (h 0 1) (by norm_num)

-- Not proved here, though the rules may settle it: left-unital, right-unital, inversible, right-inversible, left-absorbant, right-absorbant, right-divisible

theorem torsion_free : Binary.TorsionFree Nat.mul :=
  Repeats.conical (e := 1) (fun a => ⟨Nat.mul_one a, Nat.one_mul a⟩) fun a b (h : a * b = 1) =>
    Nat.dvd_one.mp ⟨a, by rw [Nat.mul_comm, h]⟩

theorem radicable : ¬ Binary.Radicable Nat.mul :=
  Radicable.not_square (a := 2) fun x h => by
    have h : x * x = 2 := h
    rcases Nat.lt_or_ge x 2 with l | l
    · interval_cases x <;> simp at h
    · nlinarith

theorem rigid : ¬ Binary.Rigid Nat.mul :=
  Symmetries.nat_mul

end binary.nat.mul
