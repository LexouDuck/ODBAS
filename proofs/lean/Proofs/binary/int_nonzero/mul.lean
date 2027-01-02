import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Part
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries
import Proofs.binary.nat.add

/-! (ℤ*, ×) -/

namespace binary.int_nonzero.mul
open Odbas

private theorem part : Part.Of (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) Nat.add
    fun n => ⟨2 ^ n, pow_ne_zero n two_ne_zero⟩ where
  injective h := Int.pow_right_injective (by decide) (congrArg Subtype.val h)
  same a b := Subtype.ext (pow_add 2 a b).symm
private theorem two (x : ℤ) : x * 2 ≠ 1 := fun h => by omega

theorem closed :
    Binary.Closed (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  fun _ _ => ⟨_, rfl⟩

theorem well_defined :
    Binary.WellDefined (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  by
  rintro a b c d rfl rfl; rfl

theorem commutative :
    Binary.Commutative (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  fun a b => Subtype.ext (mul_comm a.1 b.1)

theorem associative :
    Binary.Associative (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  fun a b c => Subtype.ext (mul_assoc a.1 b.1 c.1)

theorem unital :
    Binary.Unital (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  ⟨⟨1, one_ne_zero⟩, fun a => ⟨Subtype.ext (mul_one a.1), Subtype.ext (one_mul a.1)⟩, fun e h =>
  Subtype.ext ((mul_one e.1).symm.trans (congrArg Subtype.val (h ⟨1, one_ne_zero⟩).2))⟩

theorem left_cancellative :
    Binary.LeftCancellative (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  fun a b c h => Subtype.ext (mul_left_cancel₀ a.2 (congrArg Subtype.val h))

theorem left_inversible :
    ¬ Binary.LeftInversible (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  fun ⟨e, n, h⟩ => by
  have e1 : e.1 = 1 := (mul_one e.1).symm.trans (congrArg Subtype.val (n ⟨1, one_ne_zero⟩).2)
  obtain ⟨b, h⟩ := h ⟨2, two_ne_zero⟩
  exact two b.1 ((congrArg Subtype.val h).trans e1)

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  fun ⟨z, h⟩ => by
  have h : z.1 * 2 = z.1 := congrArg Subtype.val (h ⟨2, two_ne_zero⟩)
  have := z.2; omega

theorem regular :
    ¬ Binary.Regular (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  fun h => by
  obtain ⟨x, h⟩ := h ⟨2, two_ne_zero⟩
  have h : 2 * x.1 * 2 = 2 := congrArg Subtype.val h
  omega

theorem left_divisible :
    ¬ Binary.LeftDivisible (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h ⟨2, two_ne_zero⟩ ⟨1, one_ne_zero⟩
  exact two x.1 (congrArg Subtype.val h)

theorem idempotent :
    ¬ Binary.Idempotent (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  Part.idempotent part binary.nat.add.idempotent

theorem unipotent :
    ¬ Binary.Unipotent (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  Part.unipotent part binary.nat.add.unipotent

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  Part.leftZeropotent part binary.nat.add.left_zeropotent

theorem left_unar :
    ¬ Binary.LeftUnar (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  Part.leftUnar part binary.nat.add.left_unar

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  Part.leftAutodistributive part binary.nat.add.left_autodistributive

theorem left_zero :
    ¬ Binary.LeftZero (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  Part.leftZero part binary.nat.add.left_zero

theorem right_zero :
    ¬ Binary.RightZero (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  Part.rightZero part binary.nat.add.right_zero

theorem conservative :
    ¬ Binary.Conservative (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  Part.conservative part binary.nat.add.conservative

theorem central :
    ¬ Binary.Central (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  Part.central part binary.nat.add.central

theorem torsion_free :
    ¬ Binary.TorsionFree (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  Repeats.torsion (e := ⟨1, by norm_num⟩) ⟨-1, by norm_num⟩ 1 (fun a => ⟨Subtype.ext (mul_one a.1), Subtype.ext (one_mul a.1)⟩)
    (Subtype.ext (by show (-1 : ℤ) * -1 = 1; rw [neg_mul_neg, one_mul])) fun h => by have h := congrArg Subtype.val h; change (-1 : ℤ) = 1 at h; norm_num at h

theorem radicable :
    ¬ Binary.Radicable (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  Radicable.not_square (a := ⟨-1, by norm_num⟩) fun x h => by
    have h : x.1 * x.1 = -1 := congrArg Subtype.val h
    nlinarith [mul_self_nonneg x.1]

theorem rigid :
    ¬ Binary.Rigid (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0} → {x : ℤ // x ≠ 0}) :=
  Symmetries.not_rigid (fun x => ⟨Symmetries.twist x.1, Symmetries.twist_ne x.2⟩) (fun _ => Subtype.ext (Symmetries.twist_twist _))
  (fun _ _ => Subtype.ext (Symmetries.twist_mul _ _)) (a := ⟨2, two_ne_zero⟩) fun h =>
    absurd (Symmetries.twist_two.symm.trans (congrArg Subtype.val h)) (by decide)

end binary.int_nonzero.mul
