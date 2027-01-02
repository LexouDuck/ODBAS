import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.SetOperations
import Odbas.Symmetries

/-! (Set, ∪) -/

namespace binary.set.union
open Odbas Odbas.Sets Odbas.Binary

private theorem comm (a b : ZFSet.{0}) : a ∪ b = b ∪ a := ZFSet.ext fun x => by simp [or_comm]
private theorem idem (a : ZFSet.{0}) : a ∪ a = a := ZFSet.ext fun x => by simp
private theorem not_empty_left {b : ZFSet.{0}} (h : {∅} ∪ b = ∅) : False := by
  have : ∅ ∈ ({∅} : ZFSet) ∪ b := ZFSet.mem_union.mpr (.inl mem_self)
  rw [h] at this; exact ZFSet.notMem_empty ∅ this
private theorem not_empty_right {b : ZFSet.{0}} (h : b ∪ {∅} = ∅) : False :=
  not_empty_left ((comm _ _).trans h)

theorem closed : Binary.Closed ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun _ _ => ⟨_, rfl⟩

theorem unital : Binary.Unital ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  ⟨∅, fun a => by constructor <;> exact ZFSet.ext fun x => by simp, fun e h => by
  rw [← (h ∅).2]; exact ZFSet.ext fun x => by simp⟩

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun ⟨e, h, i⟩ => by
  have zero : e = ∅ := by
    rcases h with h | h <;> rw [← h ∅] <;> exact ZFSet.ext fun x => by simp
  obtain ⟨b, h, _⟩ := i {∅}
  exact not_empty_left (h.trans zero)

theorem uniquely_regular : Binary.UniquelyRegular ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a => by
  refine ⟨a, ⟨?_, ?_⟩, fun x ⟨h, k⟩ => ?_⟩
  · simp only [idem]
  · simp only [idem]
  · refine ZFSet.ext fun y => ?_
    have h := ZFSet.ext_iff.mp h y
    have k := ZFSet.ext_iff.mp k y
    simp only [ZFSet.mem_union] at h k; tauto

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa using h (of true false false) (of false false false) (of true false false)

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa using h (of true false false) (of false false false) (of true false false)

theorem associative : Binary.Associative ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union]; tauto

theorem flexible : Binary.Flexible ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union]; tauto

theorem commutative : Binary.Commutative ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union]; tauto

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun ⟨z, h⟩ => union_not_absorbant z h

theorem right_absorbant : ¬ Binary.RightAbsorbant ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun ⟨z, h⟩ =>
  union_not_absorbant z fun a => (comm z a).trans (h a)

theorem idempotent : Binary.Idempotent ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union]; tauto

theorem conservative : ¬ Binary.Conservative ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of true false false) (of false true false)

theorem unipotent : ¬ Binary.Unipotent ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of false false false) (of true false false)

theorem periodic : ¬ Binary.Periodic ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun ⟨e, h, p⟩ => by
  have zero : e = ∅ := by rw [← (h ∅).2]; exact ZFSet.ext fun x => by simp
  have same : ∀ n, power ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) {∅} n = {∅} := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg (· ∪ {∅}) ih).trans (idem _)
  obtain ⟨n, hn⟩ := p {∅}
  exact singleton_ne_empty ∅ ((same n).symm.trans (hn.trans zero))

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of false false false) (of true false false)

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa using h (of false false false) (of true false false)

theorem well_defined : Binary.WellDefined ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := by
  rintro a b c d rfl rfl; rfl

theorem left_unar : ¬ Binary.LeftUnar ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of false false false) (of false false false) (of true false false)

theorem right_unar : ¬ Binary.RightUnar ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of false false false) (of false false false) (of true false false)

theorem left_zero : ¬ Binary.LeftZero ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of false false false) (of true false false)

theorem right_zero : ¬ Binary.RightZero ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of true false false) (of false false false)

theorem left_autodistributive :
    Binary.LeftAutodistributive ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union]; tauto

theorem right_autodistributive :
    Binary.RightAutodistributive ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union]; tauto

theorem moufang : Binary.Moufang ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union]; tauto

theorem left_alternative : Binary.LeftAlternative ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union]; tauto

theorem right_alternative :
    Binary.RightAlternative ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union]; tauto

theorem left_semimedial : Binary.LeftSemimedial ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union]; tauto

theorem right_semimedial : Binary.RightSemimedial ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union]; tauto

theorem medial : Binary.Medial ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c d => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union]; tauto

theorem jordan_identity : Binary.JordanIdentity ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union]; tauto

theorem central : ¬ Binary.Central ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := fun h => by
  simpa using h (of false false false) (of false false false) (of true false false)

theorem left_divisible : ¬ Binary.LeftDivisible ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h {∅} ∅; exact not_empty_right h

theorem right_divisible : ¬ Binary.RightDivisible ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h {∅} ∅; exact not_empty_left h

theorem rigid : ¬ Binary.Rigid ((· ∪ ·) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  Symmetries.sets (· ∨ ·) fun _ _ _ => ZFSet.mem_union

end binary.set.union
