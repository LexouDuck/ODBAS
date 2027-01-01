import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Units
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Orders
import Odbas.Relations

/-! The orders on parts of the numbers: which ends and which gaps they have. All the rest follows, in
`Odbas/Relations.lean`. -/

namespace Odbas.PartOrders
set_option linter.unusedSectionVars false
open Relations

/-! ### Two lemmas for the numbers of a part -/

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- There is no gap in a part that has the middle of any two of its elements. -/
theorem middle {P : K → Prop} (h : ∀ {a b}, P a → P b → P ((a + b) / 2)) (a b : {x // P x}) (l : a < b) :
    ∃ x, a < x ∧ x < b :=
  ⟨⟨_, h a.2 b.2⟩, left_lt_add_div_two.mpr l, add_div_two_lt_right.mpr l⟩
/-- Three numbers in a row. -/
theorem row {P : K → Prop} {a b c : K} (ha : P a) (hb : P b) (hc : P c) (h : a < b) (k : b < c) :
    Chain (· < · : {x // P x} → {x // P x} → Prop) := .of (less _).toStrict ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, h, k⟩

/-! ### Above 0 -/

theorem positive : Line (· < · : {x : K // 0 < x} → {x : K // 0 < x} → Prop) :=
  have : DenselyOrdered {x : K // 0 < x} := ⟨middle fun h k => by positivity⟩
  have : Nonempty {x : K // 0 < x} := ⟨⟨1, one_pos⟩⟩
  line _

/-! ### From 0 on -/

theorem nonneg_row : Chain (· < · : {x : K // 0 ≤ x} → {x : K // 0 ≤ x} → Prop) :=
  row le_rfl zero_le_one zero_le_two one_pos one_lt_two
theorem nonneg_middle : ∀ a b : {x : K // 0 ≤ x}, a < b → ∃ x, a < x ∧ x < b := middle fun h k => by positivity
theorem nonneg_up (a : {x : K // 0 ≤ x}) : ∃ b, a < b :=
  ⟨⟨a.1 + 1, add_nonneg a.2 zero_le_one⟩, lt_add_one a.1⟩
theorem nonneg_bottom (a : {x : K // 0 ≤ x}) : ¬ a < ⟨0, le_rfl⟩ := not_lt.mpr a.2

/-! ### All but 0 -/

theorem nonzero : Line (· < · : Kˣ → Kˣ → Prop) where
  total := lt_trichotomy
  toChain := .of (less _).toStrict ⟨1, Units.mk0 2 two_ne_zero, Units.mk0 3 three_ne_zero,
    Units.val_lt_val.mp (by simp [one_lt_two]), Units.val_lt_val.mp (by simp; norm_num)⟩
  up a := by
    have h : (0 : K) < |a.val| + 1 := by positivity
    exact ⟨Units.mk0 _ h.ne', Units.val_lt_val.mp ((le_abs_self _).trans_lt (lt_add_one _))⟩
  down a := by
    have h : -(|a.val| + 1) < (0 : K) := neg_lt_zero.mpr (by positivity)
    exact ⟨Units.mk0 _ h.ne, Units.val_lt_val.mp (by
      rw [Units.val_mk0]; linarith [neg_abs_le a.val])⟩
  between {a b} l := by
    replace l := Units.val_lt_val.mpr l
    -- the middle, or when that is 0, the middle between it and `a`
    by_cases h : a.val + b.val = 0
    · have k : a.val < 0 := by linarith
      exact ⟨Units.mk0 (a.val / 2) (by linarith), Units.val_lt_val.mp (by rw [Units.val_mk0]; linarith),
        Units.val_lt_val.mp (by rw [Units.val_mk0]; linarith)⟩
    · exact ⟨Units.mk0 ((a.val + b.val) / 2) (div_ne_zero h two_ne_zero),
        Units.val_lt_val.mp (by rw [Units.val_mk0]; linarith), Units.val_lt_val.mp (by rw [Units.val_mk0]; linarith)⟩

/-! ### Intervals -/

variable {m n : K}

theorem interval_row (h : m < n) : Chain (· < · : {x : K // m ≤ x ∧ x ≤ n} → {x : K // m ≤ x ∧ x ≤ n} → Prop) :=
  row (b := (m + n) / 2) ⟨le_rfl, h.le⟩ ⟨by linarith, by linarith⟩ ⟨h.le, le_rfl⟩ (by linarith) (by linarith)
theorem interval_middle : ∀ a b : {x : K // m ≤ x ∧ x ≤ n}, a < b → ∃ x, a < x ∧ x < b :=
  middle fun h k => ⟨by linarith [h.1, k.1], by linarith [h.2, k.2]⟩
theorem interval_bottom {h : m ≤ m ∧ m ≤ n} (a : {x : K // m ≤ x ∧ x ≤ n}) : ¬ a < ⟨m, h⟩ := not_lt.mpr a.2.1
theorem interval_top {h : m ≤ n ∧ n ≤ n} (a : {x : K // m ≤ x ∧ x ≤ n}) : ¬ ⟨n, h⟩ < a := not_lt.mpr a.2.2

theorem open_interval (h : m < n) : Line (· < · : {x : K // m < x ∧ x < n} → {x : K // m < x ∧ x < n} → Prop) where
  total := lt_trichotomy
  toChain := row (a := (3 * m + n) / 4) (b := (m + n) / 2) (c := (m + 3 * n) / 4)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
  up a := ⟨⟨(a.1 + n) / 2, by linarith [a.2.1, a.2.2], by linarith [a.2.2]⟩, Subtype.coe_lt_coe.mp (by
    show a.1 < (a.1 + n) / 2; linarith [a.2.2])⟩
  down a := ⟨⟨(m + a.1) / 2, by linarith [a.2.1], by linarith [a.2.1, a.2.2]⟩, Subtype.coe_lt_coe.mp (by
    show (m + a.1) / 2 < a.1; linarith [a.2.1])⟩
  between {a b} := middle (fun h k => ⟨by linarith [h.1, k.1], by linarith [h.2, k.2]⟩) a b
end

/-! ### Whole numbers without 0 -/

theorem nat_row : Chain (· < · : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) :=
  .of (less _).toStrict ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, by decide, by decide⟩
theorem nat_up (a : {x : ℕ // x ≠ 0}) : ∃ b, a < b := ⟨⟨a + 1, by omega⟩, Nat.lt_succ_self a.1⟩
theorem nat_bottom (a : {x : ℕ // x ≠ 0}) : ¬ a < ⟨1, by decide⟩ := not_lt.mpr (Nat.one_le_iff_ne_zero.mpr a.2)
theorem nat_gap : ¬ Endorelation.Dense (· < · : {x : ℕ // x ≠ 0} → {x : ℕ // x ≠ 0} → Prop) := fun h => by
  obtain ⟨x, k, l⟩ := h ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  have k : 1 < x.1 := k; have l : x.1 < 2 := l; omega
def nat_climb (i : ℕ) : {x : ℕ // x ≠ 0} := ⟨i + 1, by omega⟩
theorem nat_climbs (i : ℕ) : nat_climb i < nat_climb (i + 1) := Nat.lt_succ_self (i + 1)

theorem int_row : Chain (· < · : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) :=
  .of (less _).toStrict ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, by decide, by decide⟩
theorem int_up (a : {x : ℤ // x ≠ 0}) : ∃ b, a < b := ⟨⟨a.1.natAbs + 1, by omega⟩, Subtype.coe_lt_coe.mp (by
  show a.1 < a.1.natAbs + 1; omega)⟩
theorem int_down (a : {x : ℤ // x ≠ 0}) : ∃ b, b < a := ⟨⟨-(a.1.natAbs + 1), by omega⟩, Subtype.coe_lt_coe.mp (by
  show -((a.1.natAbs : ℤ) + 1) < a.1; omega)⟩
theorem int_gap : ¬ Endorelation.Dense (· < · : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → Prop) := fun h => by
  obtain ⟨x, k, l⟩ := h ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  have k : 1 < x.1 := k; have l : x.1 < 2 := l; omega
def int_climb (i : ℕ) : {x : ℤ // x ≠ 0} := ⟨i + 1, by omega⟩
theorem int_climbs (i : ℕ) : int_climb i < int_climb (i + 1) := Subtype.coe_lt_coe.mp (by
  show (i : ℤ) + 1 < (i + 1 : ℕ) + 1; omega)
def int_drop (i : ℕ) : {x : ℤ // x ≠ 0} := ⟨-(i + 1), by omega⟩
theorem int_drops (i : ℕ) : int_drop (i + 1) < int_drop i := Subtype.coe_lt_coe.mp (by
  show -(((i + 1 : ℕ) : ℤ) + 1) < -(i + 1); omega)

/-! ### The remainders 0, …, n − 1 -/

section
variable (n : ℕ) [NeZero n]
/-- The order of the remainders. -/
theorem remainders : Total (fun a b : ZMod n => a.val < b.val) where
  irrefl a := lt_irrefl a.val
  trans := lt_trans
  total a b := (lt_trichotomy a.val b.val).imp_right (.imp_left (ZMod.val_injective n ·))
theorem remainder_le (a b : ZMod n) : a.val ≤ b.val ↔ a.val < b.val ∨ a = b :=
  le_iff_lt_or_eq.trans (or_congr_right (ZMod.val_injective n).eq_iff)
theorem remainder_ge (a b : ZMod n) : a.val ≥ b.val ↔ b.val < a.val ∨ a = b :=
  (remainder_le n b a).trans (or_congr_right eq_comm)
theorem remainder_bottom (a : ZMod n) : ¬ a.val < (0 : ZMod n).val := by rw [ZMod.val_zero]; exact a.val.not_lt_zero
theorem remainder_top (a : ZMod n) : ¬ (-1 : ZMod n).val < a.val := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [ZMod.val_neg_one]; exact (Nat.lt_succ_iff.mp a.val_lt).not_gt
theorem remainder_wf : _root_.WellFounded fun a b : ZMod n => a.val < b.val := (measure ZMod.val).wf
theorem remainder_wf' : _root_.WellFounded fun a b : ZMod n => b.val < a.val :=
  Subrelation.wf (fun {a b} (h : b.val < a.val) => show n - a.val < n - b.val by have := a.val_lt; omega)
    (measure fun a : ZMod n => n - a.val).wf
end
section
variable (n : ℕ) [Fact (1 < n)]
theorem remainder_pair : Pair fun a b : ZMod n => a.val < b.val :=
  haveI : NeZero n := ⟨(zero_lt_one.trans Fact.out).ne'⟩
  ⟨(remainders n).toStrict, 0, 1, by rw [ZMod.val_zero, ZMod.val_one]; exact one_pos⟩
/-- There is nothing between 0 and 1. -/
theorem remainder_gap : ¬ Endorelation.Dense fun a b : ZMod n => a.val < b.val := fun h => by
  obtain ⟨x, k, l⟩ := h 0 1 (by show (0 : ZMod n).val < (1 : ZMod n).val; rw [ZMod.val_zero, ZMod.val_one]; exact one_pos)
  have k : (0 : ZMod n).val < x.val := k
  have l : x.val < (1 : ZMod n).val := l
  rw [ZMod.val_zero] at k; rw [ZMod.val_one] at l; omega
end
theorem remainder_row : Chain fun a b : ZMod 3 => a.val < b.val :=
  .of (remainders 3).toStrict ⟨0, 1, 2, by decide, by decide⟩

end Odbas.PartOrders
