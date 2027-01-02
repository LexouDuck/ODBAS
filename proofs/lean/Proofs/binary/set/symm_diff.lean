import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.SetOperations
import Odbas.Symmetries
import Odbas.Towers

/-! (Set, ▵) -/

namespace binary.set.symm_diff
open Odbas Odbas.Sets Odbas.Binary

theorem closed :
    Binary.Closed (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun _ _ => ⟨_, rfl⟩

theorem unital :
    Binary.Unital (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  ⟨∅, fun a => by constructor <;> exact ZFSet.ext fun x => by simp, fun e h => by
  rw [← (h ∅).2]; exact ZFSet.ext fun x => by simp⟩

theorem inversible :
    Binary.Inversible (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  ⟨∅, fun a => by constructor <;> exact ZFSet.ext fun x => by simp, fun a =>
  ⟨a, ZFSet.ext fun x => by simp, ZFSet.ext fun x => by simp⟩⟩

theorem left_cancellative :
    Binary.LeftCancellative (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c h => ZFSet.ext fun x => by
  have := ZFSet.ext_iff.mp h x
  simp only [ZFSet.mem_union, ZFSet.mem_sdiff] at this; tauto

theorem right_cancellative :
    Binary.RightCancellative (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c h => ZFSet.ext fun x => by
  have := ZFSet.ext_iff.mp h x
  simp only [ZFSet.mem_union, ZFSet.mem_sdiff] at this; tauto

theorem associative :
    Binary.Associative (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union, ZFSet.mem_sdiff]; tauto

theorem flexible :
    Binary.Flexible (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union, ZFSet.mem_sdiff]; tauto

theorem commutative :
    Binary.Commutative (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union, ZFSet.mem_sdiff]; tauto

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun ⟨z, h⟩ =>
  singleton_ne_empty ∅ (left_cancellative z _ _ ((h {∅}).trans (h ∅).symm))

theorem right_absorbant :
    ¬ Binary.RightAbsorbant (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun ⟨z, h⟩ =>
  singleton_ne_empty ∅ (right_cancellative z _ _ ((h {∅}).trans (h ∅).symm))

theorem idempotent :
    ¬ Binary.Idempotent (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of true false false)

theorem conservative :
    ¬ Binary.Conservative (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of true false false) (of true false false)

theorem unipotent :
    Binary.Unipotent (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union, ZFSet.mem_sdiff]; tauto

theorem periodic :
    Binary.Periodic (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  ⟨∅, fun a => by constructor <;> exact ZFSet.ext fun x => by simp, fun a =>
  ⟨1, ZFSet.ext fun x => by simp⟩⟩

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of false false false) (of true false false)

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of false false false) (of true false false)

theorem well_defined :
    Binary.WellDefined (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) := by
  rintro a b c d rfl rfl; rfl

theorem left_unar :
    ¬ Binary.LeftUnar (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of false false false) (of false false false) (of true false false)

theorem right_unar :
    ¬ Binary.RightUnar (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of false false false) (of false false false) (of true false false)

theorem left_zero :
    ¬ Binary.LeftZero (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of false false false) (of true false false)

theorem right_zero :
    ¬ Binary.RightZero (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of true false false) (of false false false)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of true false false) (of false false false) (of false false false)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of true false false) (of false false false) (of false false false)

theorem moufang :
    Binary.Moufang (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union, ZFSet.mem_sdiff]; tauto

theorem left_alternative :
    Binary.LeftAlternative (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union, ZFSet.mem_sdiff]; tauto

theorem right_alternative :
    Binary.RightAlternative (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union, ZFSet.mem_sdiff]; tauto

theorem left_semimedial :
    Binary.LeftSemimedial (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union, ZFSet.mem_sdiff]; tauto

theorem right_semimedial :
    Binary.RightSemimedial (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union, ZFSet.mem_sdiff]; tauto

theorem medial :
    Binary.Medial (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b c d => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union, ZFSet.mem_sdiff]; tauto

theorem jordan_identity :
    Binary.JordanIdentity (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun a b => ZFSet.ext fun x => by
  simp only [ZFSet.mem_union, ZFSet.mem_sdiff]; tauto

theorem central :
    ¬ Binary.Central (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  fun h => by
  simpa using h (of false false false) (of false false false) (of true false false)

private theorem same {a b : ZFSet.{0}} (e : (a \ b) ∪ (b \ a) = ∅) : a = b := ZFSet.ext fun x => by
  have := ZFSet.ext_iff.mp e x
  simp only [ZFSet.mem_union, ZFSet.mem_sdiff, ZFSet.notMem_empty, iff_false] at this
  tauto

private theorem one_ne : ({∅} : ZFSet.{0}) ≠ ∅ := fun h => by
  have : (∅ : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) := ZFSet.mem_singleton.mpr rfl
  rw [h] at this; exact ZFSet.notMem_empty ∅ this

theorem simple : ¬ Binary.Simple (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  Towers.not_simple_of (e := (∅ : ZFSet.{0})) (a := {∅}) (b := {{∅}}) (N := fun s => s ⊆ {∅})
  (fun a => ⟨by ext; simp, by ext; simp⟩)
  ⟨fun x h => absurd h (ZFSet.notMem_empty x), fun a b h k x m => by
      simp only [ZFSet.mem_union, ZFSet.mem_sdiff] at m
      exact m.elim (fun m => h m.1) fun m => k m.1,
    fun a b e k => by rwa [← same e], fun a b n e k => by
      obtain rfl := same e
      intro x m
      refine k ?_
      simp only [ZFSet.mem_union, ZFSet.mem_sdiff] at m
      tauto⟩
  (fun _ h => h) one_ne
  (fun h => by
    have k : ({∅} : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) := h (show ({∅} : ZFSet.{0}) ∈ ({{∅}} : ZFSet.{0}) from ZFSet.mem_singleton.mpr rfl)
    exact one_ne (ZFSet.mem_singleton.mp k))

theorem rigid : ¬ Binary.Rigid (fun a b => (a \ b) ∪ (b \ a) : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :=
  Symmetries.sets (fun a b => a ∧ ¬ b ∨ b ∧ ¬ a) fun _ _ _ => by simp only [ZFSet.mem_union, ZFSet.mem_sdiff]

end binary.set.symm_diff
