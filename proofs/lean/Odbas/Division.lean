import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Partial

/-! Division, in every field, and what of it is left when multiplication is not commutative. -/

namespace Odbas.Division
open Partial

/-- `a ÷ b` is defined, and is `c`. -/
abbrev div {K : Type*} [DivisionRing K] (a b c : K) : Prop := b ≠ 0 ∧ a / b = c

section
variable {K : Type*} [DivisionRing K]

theorem no (a c : K) : ¬ div a 0 c := fun h => h.1 rfl
/-- The same without a division, for `decide` to use. -/
theorem by_mul (a b c : K) : (b ≠ 0 ∧ a / b = c) ↔ b ≠ 0 ∧ c * b = a := by
  constructor <;> rintro ⟨h, rfl⟩ <;> simp [h]
theorem at_one (a : K) : div a 1 a := ⟨one_ne_zero, div_one a⟩

theorem rightUnital : RightUnital (div : K → K → K → Prop) :=
  ⟨1, at_one, fun e h => by
    obtain ⟨h0, h1⟩ := h 1
    exact ((div_eq_iff h0).mp h1).trans (one_mul e) |>.symm⟩
theorem rightCancellative : RightCancellative (div : K → K → K → Prop) :=
  fun a b c x ⟨h, hb⟩ ⟨_, hc⟩ => by
    rw [div_eq_iff h] at hb hc; rw [hb, hc]
theorem wellDefined : WellDefined (div : K → K → K → Prop) := by
  rintro a b c d x y rfl rfl ⟨_, h⟩ ⟨_, g⟩; exact h.symm.trans g
theorem rightSemimedial : RightSemimedial (div : K → K → K → Prop) := fun a b c v => by
  constructor
  · rintro ⟨x, y, ⟨hc, rfl⟩, ⟨ha, rfl⟩, ⟨_, rfl⟩⟩
    refine ⟨_, _, ⟨ha, rfl⟩, ⟨ha, rfl⟩, div_ne_zero hc ha, ?_⟩
    rw [div_self ha, div_one, div_div_div_cancel_right₀ ha]
  · rintro ⟨x, y, ⟨ha, rfl⟩, ⟨_, rfl⟩, ⟨h, rfl⟩⟩
    have hc : c ≠ 0 := fun e => h (by rw [e, zero_div])
    refine ⟨_, _, ⟨hc, rfl⟩, ⟨ha, rfl⟩, by rw [div_self ha]; exact one_ne_zero, ?_⟩
    rw [div_self ha, div_one, div_div_div_cancel_right₀ ha]
theorem jordanIdentity : JordanIdentity (div : K → K → K → Prop) := fun a b v => by
  constructor
  · rintro ⟨x, y, ⟨hb, rfl⟩, ⟨ha, rfl⟩, ⟨_, rfl⟩⟩
    refine ⟨_, _, ⟨ha, rfl⟩, ⟨by rw [div_self ha]; exact one_ne_zero, rfl⟩, ?_, ?_⟩
    · rw [div_self ha, div_one]; exact hb
    · rw [div_self ha, div_one, div_one]
  · rintro ⟨x, y, ⟨ha, rfl⟩, ⟨_, rfl⟩, ⟨h, rfl⟩⟩
    rw [div_self ha, div_one] at h
    refine ⟨_, _, ⟨h, rfl⟩, ⟨ha, rfl⟩, by rw [div_self ha]; exact one_ne_zero, ?_⟩
    rw [div_self ha, div_one, div_one]
theorem not_rightAbsorbant : ¬ RightAbsorbant (div : K → K → K → Prop) := fun ⟨z, h⟩ => by
  obtain ⟨h0, h1⟩ := h 0; rw [zero_div] at h1; exact h0 h1.symm
theorem not_leftCancellative [CharZero K] : ¬ LeftCancellative (div : K → K → K → Prop) :=
  fun h => absurd (h 0 1 2 0 (by norm_num [div]) (by norm_num [div])) (by norm_num [div])
theorem not_rightDivisible : ¬ RightDivisible (div : K → K → K → Prop) := fun h => by
  obtain ⟨y, ⟨_, h1⟩, _⟩ := h 0 1; rw [zero_div] at h1; exact zero_ne_one h1
theorem not_rightUnar : ¬ RightUnar (div : K → K → K → Prop) := fun h =>
  zero_ne_one (((h 1 0 1 0).mp ⟨one_ne_zero, zero_div 1⟩).2.symm.trans (div_one 1))
theorem not_associative [CharZero K] : ¬ Associative (div : K → K → K → Prop) :=
  fun h => absurd (h 1 1 2 (1/2)) (by norm_num [div])
theorem not_flexible [CharZero K] : ¬ Flexible (div : K → K → K → Prop) :=
  fun h => absurd (h 2 1 1) (by norm_num [div])
theorem not_leftZeropotent [CharZero K] : ¬ LeftZeropotent (div : K → K → K → Prop) :=
  fun h => absurd (h 1 2 2) (by norm_num [div])
theorem not_leftAutodistributive [CharZero K] : ¬ LeftAutodistributive (div : K → K → K → Prop) :=
  fun h => absurd (h 2 1 1 2) (by norm_num [div])
theorem not_rightAutodistributive [CharZero K] : ¬ RightAutodistributive (div : K → K → K → Prop) :=
  fun h => absurd (h 2 1 1 (1/2)) (by norm_num [div])
theorem not_leftAlternative [CharZero K] : ¬ LeftAlternative (div : K → K → K → Prop) :=
  fun h => absurd (h 1 2 (1/2)) (by norm_num [div])
theorem not_rightAlternative [CharZero K] : ¬ RightAlternative (div : K → K → K → Prop) :=
  fun h => absurd (h 2 1 (1/4)) (by norm_num [div])
theorem not_moufang [CharZero K] : ¬ Moufang (div : K → K → K → Prop) :=
  fun h => absurd (h 2 1 1 4) (by norm_num [div])
theorem not_powerAssociative [CharZero K] : ¬ PowerAssociative (div : K → K → K → Prop) :=
  fun h => absurd (h 2 0 1 (1/2)) (by norm_num [div, Power])
end

section
variable {K : Type*} [Field K]

theorem medial : Medial (div : K → K → K → Prop) := fun a b c d v => by
  constructor
  · rintro ⟨x, y, ⟨hb, rfl⟩, ⟨hd, rfl⟩, ⟨h, rfl⟩⟩
    have hc : c ≠ 0 := fun e => h (by rw [e, zero_div])
    exact ⟨_, _, ⟨hc, rfl⟩, ⟨hd, rfl⟩, div_ne_zero hb hd, by field_simp⟩
  · rintro ⟨x, y, ⟨hc, rfl⟩, ⟨hd, rfl⟩, ⟨h, rfl⟩⟩
    have hb : b ≠ 0 := fun e => h (by rw [e, zero_div])
    exact ⟨_, _, ⟨hb, rfl⟩, ⟨hd, rfl⟩, div_ne_zero hc hd, by field_simp⟩
theorem leftSemimedial : LeftSemimedial (div : K → K → K → Prop) := fun a b c v =>
  medial a a b c v

end
end Odbas.Division
