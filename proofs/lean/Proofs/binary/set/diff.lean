import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.SetOperations
import Odbas.Symmetries

/-! (Set, ∖) -/

namespace binary.set.diff
open Odbas Odbas.Sets Odbas.Binary

theorem closed : Binary.Closed ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun _ _ => ⟨_, rfl⟩

theorem unital : ¬ Binary.Unital ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun ⟨e, h, _⟩ =>
  (ZFSet.mem_sdiff.mp ((h {∅}).2.symm ▸ mem_self)).2 mem_self

theorem left_unital : ¬ Binary.LeftUnital ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun ⟨e, h, _⟩ =>
  (ZFSet.mem_sdiff.mp ((h {∅}).symm ▸ mem_self)).2 mem_self

theorem right_unital : Binary.RightUnital ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  ⟨∅, fun a => ZFSet.ext fun x => by simp, fun e h => by
  rw [← h e]; exact ZFSet.ext fun x => by simp⟩

theorem weakly_inversible :
    Binary.WeaklyInversible ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  ⟨∅, .inr fun a => ZFSet.ext fun x => by simp, fun a =>
  ⟨a, ZFSet.ext fun x => by simp, ZFSet.ext fun x => by simp⟩⟩

theorem regular : ¬ Binary.Regular ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  obtain ⟨x, h⟩ := h {∅}
  exact (ZFSet.mem_sdiff.mp (h.symm ▸ mem_self)).2 mem_self

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa using h (of false false false) (of false false false) (of true false false)

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa using h (of true false false) (of false false false) (of true false false)

theorem associative : ¬ Binary.Associative ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of true false false) (of false false false) (of true false false)

theorem flexible : ¬ Binary.Flexible ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa using h (of true false false) (of false false false)

theorem commutative : ¬ Binary.Commutative ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of false false false) (of true false false)

theorem left_absorbant : Binary.LeftAbsorbant ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  ⟨∅, fun a => ZFSet.ext fun x => by simp⟩

theorem right_absorbant : ¬ Binary.RightAbsorbant ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun ⟨z, h⟩ => by
  have zero : z = ∅ := by rw [← h ∅]; exact ZFSet.ext fun x => by simp
  have := h {∅}; rw [zero] at this
  exact singleton_ne_empty ∅ ((ZFSet.ext fun x => by simp).trans this)

theorem idempotent : ¬ Binary.Idempotent ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of true false false)

theorem conservative : ¬ Binary.Conservative ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of true false false) (of true false false)

theorem unipotent : Binary.Unipotent ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_sdiff]; tauto

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of false false false) (of true false false)

theorem right_zeropotent : Binary.RightZeropotent ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_sdiff]; tauto

theorem well_defined : Binary.WellDefined ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := by
  rintro a b c d rfl rfl; rfl

theorem left_unar : ¬ Binary.LeftUnar ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of true false false) (of false false false) (of true false false)

theorem right_unar : ¬ Binary.RightUnar ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of false false false) (of false false false) (of true false false)

theorem left_zero : ¬ Binary.LeftZero ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of true false false) (of true false false)

theorem right_zero : ¬ Binary.RightZero ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of false false false) (of true false false)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa using h (of true false false) (of false false false) (of false false false)

theorem right_autodistributive :
    Binary.RightAutodistributive ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c => ZFSet.ext fun x => by
  simp only [ZFSet.mem_sdiff]; tauto

theorem power_associative :
    ¬ Binary.PowerAssociative ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa [power] using h (of true false false) 0 1

theorem moufang : ¬ Binary.Moufang ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa using h (of true false false) (of false false false) (of false false false)

theorem left_alternative :
    ¬ Binary.LeftAlternative ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa using h (of true false false) (of true false false)

theorem right_alternative :
    ¬ Binary.RightAlternative ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa using h (of true false false) (of true false false)

theorem left_semimedial : ¬ Binary.LeftSemimedial ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of true false false) (of false false false) (of true false false)

theorem right_semimedial :
    ¬ Binary.RightSemimedial ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa using h (of true false false) (of true false false) (of false false false)

theorem medial : ¬ Binary.Medial ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa using h (of true false false) (of false false false) (of true false false) (of true false false)

theorem jordan_identity : Binary.JordanIdentity ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_sdiff]; tauto

theorem central : ¬ Binary.Central ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa using h (of false false false) (of true false false) (of false false false)

theorem left_divisible : ¬ Binary.LeftDivisible ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h {∅} {∅}
  exact (ZFSet.mem_sdiff.mp (h.symm ▸ mem_self)).2 mem_self

theorem right_divisible : ¬ Binary.RightDivisible ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h ∅ {∅}
  exact ZFSet.notMem_empty ∅ (ZFSet.mem_sdiff.mp (h.symm ▸ mem_self)).1

theorem rigid : ¬ Binary.Rigid ((· \ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  Symmetries.sets (fun a b => a ∧ ¬ b) fun _ _ _ => ZFSet.mem_sdiff

end binary.set.diff
