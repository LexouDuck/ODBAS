import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Generic
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries

/-! (ℕ, +) -/

namespace binary.nat.add
open Odbas Odbas.Binary

theorem closed : Closed Nat.add := by intros; grind
theorem left_cancellative : LeftCancellative Nat.add := by intros; grind
theorem right_cancellative : RightCancellative Nat.add := by intros; grind
theorem associative : Associative Nat.add := by intros; grind
theorem flexible : Flexible Nat.add := by intros; grind
theorem commutative : Commutative Nat.add := by intros; grind
theorem idempotent : ¬ Idempotent Nat.add := fun h => absurd (h 1) (by decide)
theorem unipotent : ¬ Unipotent Nat.add := fun h => absurd (h 0 1) (by decide)
theorem left_zeropotent : ¬ LeftZeropotent Nat.add := fun h => absurd (h 0 1) (by decide)
theorem right_zeropotent : ¬ RightZeropotent Nat.add := fun h => absurd (h 0 1) (by decide)
theorem well_defined : WellDefined Nat.add := by intros; grind
theorem left_unar : ¬ LeftUnar Nat.add := fun h => absurd (h 0 0 1) (by decide)
theorem right_unar : ¬ RightUnar Nat.add := fun h => absurd (h 0 0 1) (by decide)
theorem left_autodistributive : ¬ LeftAutodistributive Nat.add :=
  fun h => absurd (h 1 0 0) (by decide)
theorem right_autodistributive : ¬ RightAutodistributive Nat.add :=
  fun h => absurd (h 1 0 0) (by decide)
theorem left_alternative : LeftAlternative Nat.add := by intros; grind
theorem right_alternative : RightAlternative Nat.add := by intros; grind
theorem left_semimedial : LeftSemimedial Nat.add := by intros; grind
theorem right_semimedial : RightSemimedial Nat.add := by intros; grind
theorem medial : Medial Nat.add := by intros; grind
theorem jordan_identity : JordanIdentity Nat.add := by intros; grind

theorem unital : Unital Nat.add :=
  ⟨0, fun a => ⟨Nat.add_zero a, Nat.zero_add a⟩, fun _ h => (h 0).2⟩

theorem left_inversible : ¬ LeftInversible Nat.add := by
  intro ⟨e, n, h⟩
  have ⟨b, hb⟩ := h 1
  have e0 : e = 0 := (n 0).2
  exact Nat.succ_ne_zero b (hb.trans e0)

theorem left_absorbant : ¬ LeftAbsorbant Nat.add := fun ⟨z, h⟩ => Nat.succ_ne_self z (h 1)

theorem left_divisible : ¬ LeftDivisible Nat.add :=
  fun h => have ⟨x, hx, _⟩ := h 1 0; Nat.succ_ne_zero x hx
theorem left_zero : ¬ LeftZero Nat.add := fun h => absurd (h 0 1) (by decide)
theorem right_zero : ¬ RightZero Nat.add := fun h => absurd (h 1 0) (by decide)
theorem conservative : ¬ Conservative Nat.add := fun h => absurd (h 1 1) (by decide)

theorem regular : ¬ Binary.Regular Nat.add :=
  fun h => by have ⟨x, hx⟩ := h 1; have : 1 + x + 1 = 1 := hx; omega

theorem central : ¬ Binary.Central Nat.add := fun h => absurd (h 0 1) (by norm_num)

theorem uniquely_regular : ¬ Binary.UniquelyRegular Nat.add := fun h => absurd (h 1) (by norm_num)

-- Not proved here, though the rules may settle it: left-unital, right-unital, inversible, right-inversible, absorbant, right-absorbant, right-divisible

theorem torsion_free : Binary.TorsionFree Nat.add :=
  Repeats.conical (e := 0) (fun a => ⟨Nat.add_zero a, Nat.zero_add a⟩) fun a b (h : a + b = 0) => by omega

theorem radicable : ¬ Binary.Radicable Nat.add :=
  Radicable.not_square (a := 1) fun x h => by have h : x + x = 1 := h; omega

theorem rigid : Binary.Rigid Nat.add :=
  Symmetries.nat_add

end binary.nat.add
