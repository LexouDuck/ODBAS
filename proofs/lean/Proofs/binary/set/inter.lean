import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.SetOperations
import Odbas.Symmetries

/-! (Set, ∩) -/

namespace binary.set.inter
open Odbas Odbas.Sets Odbas.Binary

private theorem comm (a b : ZFSet.{0}) : a ∩ b = b ∩ a := ZFSet.ext fun x => by simp [and_comm]
private theorem idem (a : ZFSet.{0}) : a ∩ a = a := ZFSet.ext fun x => by simp

theorem closed : Binary.Closed ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun _ _ => ⟨_, rfl⟩

theorem unital : ¬ Binary.Unital ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun ⟨e, h, _⟩ => inter_not_neutral e fun a => (h a).2

theorem left_unital : ¬ Binary.LeftUnital ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun ⟨e, h, _⟩ => inter_not_neutral e h

theorem right_unital : ¬ Binary.RightUnital ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun ⟨e, h, _⟩ =>
  inter_not_neutral e fun a => (comm e a).trans (h a)

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun ⟨e, h, _⟩ =>
  inter_not_neutral e (h.elim id fun h a => (comm e a).trans (h a))

theorem uniquely_regular : Binary.UniquelyRegular ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a => by
  refine ⟨a, ⟨?_, ?_⟩, fun x ⟨h, k⟩ => ?_⟩
  · simp only [idem]
  · simp only [idem]
  · refine ZFSet.ext fun y => ?_
    have h := ZFSet.ext_iff.mp h y
    have k := ZFSet.ext_iff.mp k y
    simp only [ZFSet.mem_inter] at h k; tauto

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa using h (of false false false) (of false false false) (of true false false)

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa using h (of false false false) (of false false false) (of true false false)

theorem associative : Binary.Associative ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c => ZFSet.ext fun x => by
  simp only [ZFSet.mem_inter]; tauto

theorem flexible : Binary.Flexible ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_inter]; tauto

theorem commutative : Binary.Commutative ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_inter]; tauto

theorem absorbant : Binary.Absorbant ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  ⟨∅, fun a => by constructor <;> exact ZFSet.ext fun x => by simp⟩

theorem idempotent : Binary.Idempotent ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a => ZFSet.ext fun x => by
  simp only [ZFSet.mem_inter]; tauto

theorem conservative : ¬ Binary.Conservative ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of true false false) (of false true false)

theorem unipotent : ¬ Binary.Unipotent ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of false false false) (of true false false)

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of true false false) (of false false false)

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa using h (of true false false) (of false false false)

theorem well_defined : Binary.WellDefined ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := by
  rintro a b c d rfl rfl; rfl

theorem left_unar : ¬ Binary.LeftUnar ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of true false false) (of false false false) (of true false false)

theorem right_unar : ¬ Binary.RightUnar ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of true false false) (of false false false) (of true false false)

theorem left_zero : ¬ Binary.LeftZero ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of true false false) (of false false false)

theorem right_zero : ¬ Binary.RightZero ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of false false false) (of true false false)

theorem left_autodistributive :
    Binary.LeftAutodistributive ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c => ZFSet.ext fun x => by
  simp only [ZFSet.mem_inter]; tauto

theorem right_autodistributive :
    Binary.RightAutodistributive ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c => ZFSet.ext fun x => by
  simp only [ZFSet.mem_inter]; tauto

theorem moufang : Binary.Moufang ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c => ZFSet.ext fun x => by
  simp only [ZFSet.mem_inter]; tauto

theorem left_alternative : Binary.LeftAlternative ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_inter]; tauto

theorem right_alternative :
    Binary.RightAlternative ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_inter]; tauto

theorem left_semimedial : Binary.LeftSemimedial ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c => ZFSet.ext fun x => by
  simp only [ZFSet.mem_inter]; tauto

theorem right_semimedial : Binary.RightSemimedial ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c => ZFSet.ext fun x => by
  simp only [ZFSet.mem_inter]; tauto

theorem medial : Binary.Medial ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c d => ZFSet.ext fun x => by
  simp only [ZFSet.mem_inter]; tauto

theorem jordan_identity : Binary.JordanIdentity ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_inter]; tauto

theorem central : ¬ Binary.Central ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa using h (of false false false) (of true false false) (of false false false)

theorem left_divisible : ¬ Binary.LeftDivisible ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h ∅ {∅}
  exact ZFSet.notMem_empty ∅ (ZFSet.mem_inter.mp (h.symm ▸ mem_self)).2

theorem right_divisible : ¬ Binary.RightDivisible ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h ∅ {∅}
  exact ZFSet.notMem_empty ∅ (ZFSet.mem_inter.mp (h.symm ▸ mem_self)).1

theorem rigid : ¬ Binary.Rigid ((· ∩ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  Symmetries.sets (· ∧ ·) fun _ _ _ => ZFSet.mem_inter

end binary.set.inter
