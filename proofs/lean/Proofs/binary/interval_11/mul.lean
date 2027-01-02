import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas.NearMisses
import Odbas.Part
import Odbas.Radicable
import Odbas.RealSymmetries
import Odbas.Repeats
import Odbas.Symmetries
import Proofs.binary.nat.add

/-! ([-1;1], ×) -/

namespace binary.interval_11.mul
open Odbas

private theorem part : Part.Of (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) Nat.add
    fun n => ⟨(1 / 2) ^ n, le_trans (by norm_num) (show (0 : ℝ) ≤ (1 / 2) ^ n by positivity), pow_le_one₀ (by norm_num) (by norm_num)⟩ where
  injective h := pow_right_injective₀ (by norm_num) (by norm_num) (congrArg Subtype.val h)
  same a b := Subtype.ext (pow_add (1 / 2 : ℝ) a b).symm

theorem closed :
    Binary.Closed (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  fun _ _ => ⟨_, rfl⟩

theorem well_defined :
    Binary.WellDefined (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  by
  rintro a b c d rfl rfl; rfl

theorem commutative :
    Binary.Commutative (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  fun a b => Subtype.ext (mul_comm a.1 b.1)

theorem associative :
    Binary.Associative (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  fun a b c => Subtype.ext (mul_assoc a.1 b.1 c.1)

theorem unital :
    Binary.Unital (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  ⟨⟨1, by norm_num, le_rfl⟩, fun a => ⟨Subtype.ext (mul_one a.1), Subtype.ext (one_mul a.1)⟩, fun e h =>
  Subtype.ext ((mul_one e.1).symm.trans (congrArg Subtype.val (h ⟨1, by norm_num, le_rfl⟩).2))⟩

theorem absorbant :
    Binary.Absorbant (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  ⟨⟨0, by norm_num, by norm_num⟩, fun a => ⟨Subtype.ext (mul_zero a.1), Subtype.ext (zero_mul a.1)⟩⟩

theorem left_cancellative :
    ¬ Binary.LeftCancellative (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  fun h => by
  have := h ⟨0, by norm_num, by norm_num⟩ ⟨0, by norm_num, by norm_num⟩ ⟨1, by norm_num, le_rfl⟩ (Subtype.ext ((zero_mul _).trans (zero_mul _).symm))
  exact zero_ne_one (congrArg Subtype.val this)

theorem left_cancellative_except :
    Binary.Except.LeftCancellative (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) ⟨0, by norm_num, by norm_num⟩ :=
  fun a b c h _ _ e =>
  Subtype.ext (mul_left_cancel₀ (fun k => h (Subtype.ext k)) (congrArg Subtype.val e))

theorem left_inversible :
    ¬ Binary.LeftInversible (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  fun ⟨e, n, h⟩ => by
  have e1 : e.1 = 1 := (mul_one e.1).symm.trans (congrArg Subtype.val (n ⟨1, by norm_num, le_rfl⟩).2)
  obtain ⟨b, h⟩ := h ⟨0, by norm_num, by norm_num⟩
  exact zero_ne_one ((mul_zero b.1).symm.trans ((congrArg Subtype.val h).trans e1))

theorem regular :
    ¬ Binary.Regular (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  fun h => by
  obtain ⟨x, h⟩ := h ⟨1 / 2, by norm_num, by norm_num⟩
  have h : 1 / 2 * x.1 * (1 / 2) = 1 / 2 := congrArg Subtype.val h
  linarith [x.2.2]

theorem left_divisible :
    ¬ Binary.LeftDivisible (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h ⟨0, by norm_num, by norm_num⟩ ⟨1, by norm_num, le_rfl⟩
  exact zero_ne_one ((mul_zero x.1).symm.trans (congrArg Subtype.val h))

theorem idempotent :
    ¬ Binary.Idempotent (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Part.idempotent part binary.nat.add.idempotent

theorem unipotent :
    ¬ Binary.Unipotent (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Part.unipotent part binary.nat.add.unipotent

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Part.leftZeropotent part binary.nat.add.left_zeropotent

theorem left_unar :
    ¬ Binary.LeftUnar (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Part.leftUnar part binary.nat.add.left_unar

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Part.leftAutodistributive part binary.nat.add.left_autodistributive

theorem left_zero :
    ¬ Binary.LeftZero (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Part.leftZero part binary.nat.add.left_zero

theorem right_zero :
    ¬ Binary.RightZero (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Part.rightZero part binary.nat.add.right_zero

theorem conservative :
    ¬ Binary.Conservative (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Part.conservative part binary.nat.add.conservative

theorem central :
    ¬ Binary.Central (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Part.central part binary.nat.add.central

theorem right_cancellative_except :
    Binary.Except.RightCancellative (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) ⟨0, by norm_num, by norm_num⟩ :=
  fun a b c h _ _ e =>
  Subtype.ext (mul_right_cancel₀ (fun k => h (Subtype.ext k)) (congrArg Subtype.val e))

theorem torsion_free :
    ¬ Binary.TorsionFree (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Repeats.torsion (e := ⟨1, by norm_num⟩) ⟨-1, by norm_num⟩ 1 (fun a => ⟨Subtype.ext (mul_one a.1), Subtype.ext (one_mul a.1)⟩)
    (Subtype.ext (by show (-1 : ℝ) * -1 = 1; rw [neg_mul_neg, one_mul])) fun h => by have h := congrArg Subtype.val h; change (-1 : ℝ) = 1 at h; norm_num at h

theorem radicable :
    ¬ Binary.Radicable (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Radicable.not_square (a := ⟨-1, by norm_num⟩) fun x h => by
    have h : x.1 * x.1 = -1 := congrArg Subtype.val h
    nlinarith [mul_self_nonneg x.1]

theorem rigid :
    ¬ Binary.Rigid (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩ : {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Symmetries.closed_mul fun _ _ => rfl

end binary.interval_11.mul
