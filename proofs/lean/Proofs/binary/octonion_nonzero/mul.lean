import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Artin
import Odbas.InverseLaw
import Odbas.Octonions
import Odbas.Radicable
import Odbas.RealSymmetries
import Odbas.Symmetries
import Odbas.Torsion

/-! (𝕆*, ×) -/

namespace binary.octonion_nonzero.mul
open Odbas

private noncomputable abbrev op (a b : {a : Octonion // a ≠ 0}) : {a : Octonion // a ≠ 0} := ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩
private noncomputable abbrev one : {a : Octonion // a ≠ 0} := ⟨1, one_ne_zero⟩
private noncomputable abbrev two : {a : Octonion // a ≠ 0} := ⟨Hypercomplex.real 2, (Hypercomplex.real_zero 2).mpr two_ne_zero⟩
private theorem inv_ne (a : {a : Octonion // a ≠ 0}) : a.1⁻¹ ≠ 0 := fun h =>
  one_ne_zero ((Hypercomplex.mul_inv a.2).symm.trans (by rw [h, mul_zero]))
private noncomputable abbrev inv (a : {a : Octonion // a ≠ 0}) : {a : Octonion // a ≠ 0} := ⟨a.1⁻¹, inv_ne a⟩
private theorem neutral : Binary.Neutral op one := fun a =>
  ⟨Subtype.ext (mul_one a.1), Subtype.ext (one_mul a.1)⟩
private theorem only {e : {a : Octonion // a ≠ 0}} (h : Binary.Neutral op e) : e = one := (neutral e).2.symm.trans (h one).1
private theorem two_two : op two two ≠ two := fun h => Hypercomplex.square_ne (congrArg Subtype.val h)
private theorem two_one : two ≠ one := fun h => two_two (h ▸ (neutral one).1)
private theorem four_one : op two two ≠ one := fun h => by
  have : Hypercomplex.real (2 * 2) = Hypercomplex.real 1 :=
    (Hypercomplex.real_mul 2 2).symm.trans ((congrArg Subtype.val h).trans (one_smul ℝ _).symm)
  rw [Hypercomplex.real_eq] at this; norm_num at this
private theorem power_val (a : {a : Octonion // a ≠ 0}) (n : ℕ) : (Binary.power op a n).1 = Binary.power (· * ·) a.1 n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· * a.1) ih
private theorem power_two (n : ℕ) : Binary.power (· * ·) two.1 n = Hypercomplex.real (2 ^ (n + 1)) := by
  induction n with
  | zero => simp [Binary.power]
  | succ n ih => exact (congrArg (· * two.1) ih).trans (by rw [Hypercomplex.real_mul, ← pow_succ])
private abbrev i : {a : Octonion // a ≠ 0} := ⟨Octonion.i, Octonion.i_ne⟩
private abbrev j : {a : Octonion // a ≠ 0} := ⟨Octonion.j, Octonion.j_ne⟩
private abbrev l : {a : Octonion // a ≠ 0} := ⟨Octonion.l, Octonion.l_ne⟩

theorem closed :
    Binary.Closed (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun _ _ => ⟨_, rfl⟩

theorem unital :
    Binary.Unital (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  ⟨one, neutral, fun _ => only⟩

theorem inversible :
    Binary.Inversible (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  ⟨one, neutral, fun a => ⟨inv a, Subtype.ext (Hypercomplex.mul_inv a.2),
    Subtype.ext (Hypercomplex.inv_mul a.2)⟩⟩

theorem uniquely_regular :
    Binary.UniquelyRegular (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun a => by
  refine ⟨inv a, ⟨Subtype.ext ?_, Subtype.ext ?_⟩, fun y h => Subtype.ext ?_⟩
  · simp only [Hypercomplex.mul_inv a.2, one_mul]
  · simp only [Hypercomplex.inv_mul a.2, one_mul]
  obtain ⟨x, _, u⟩ := Octonion.uniquelyRegular a.1
  exact (u _ ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩).trans
    (u _ ⟨by simp only [Hypercomplex.mul_inv a.2, one_mul], by simp only [Hypercomplex.inv_mul a.2, one_mul]⟩).symm

theorem left_cancellative :
    Binary.LeftCancellative (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun a b c h => Subtype.ext (mul_left_cancel₀ a.2 (congrArg Subtype.val h))

theorem right_cancellative :
    Binary.RightCancellative (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun a b c h => Subtype.ext (mul_right_cancel₀ a.2 (congrArg Subtype.val h))

theorem associative :
    ¬ Binary.Associative (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun h => Octonion.ijl (congrArg Subtype.val (h i j l))

theorem flexible :
    Binary.Flexible (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun a b => Subtype.ext (Octonion.flexible a.1 b.1)

theorem commutative :
    ¬ Binary.Commutative (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun h => Octonion.ij (congrArg Subtype.val (h i j))

theorem anticommutative :
    ¬ Binary.Anticommutative (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun ⟨e, h, p⟩ => by
  obtain rfl := only h
  have : op (op two one) (op one two) = one := p two one
  rw [(neutral two).1, (neutral two).2] at this; exact four_one this

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun ⟨e, h, p⟩ => by
  obtain rfl := only h
  obtain ⟨c, ⟨h1, _⟩, h2⟩ := p two
  have : two = c := (neutral two).2.symm.trans ((h2 one).trans (neutral c).1)
  exact four_one (this ▸ h1)

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun ⟨e, h, p⟩ => by
  obtain rfl := only h
  obtain ⟨c, ⟨h1, _⟩, h2⟩ := p two
  have : two = c := (neutral two).1.symm.trans ((h2 one).trans (neutral c).2)
  exact four_one (this ▸ h1)

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun ⟨z, h⟩ => two_one (Subtype.ext (mul_left_cancel₀ z.2
  (congrArg Subtype.val ((h two).trans (h one).symm))))

theorem right_absorbant :
    ¬ Binary.RightAbsorbant (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun ⟨z, h⟩ => two_one (Subtype.ext (mul_right_cancel₀ z.2
  (congrArg Subtype.val ((h two).trans (h one).symm))))

theorem idempotent :
    ¬ Binary.Idempotent (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun h => two_two (h two)

theorem conservative :
    ¬ Binary.Conservative (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun h => (h two two).elim two_two two_two

theorem unipotent :
    ¬ Binary.Unipotent (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun h => four_one ((h two one).trans (neutral one).1)

theorem periodic :
    ¬ Binary.Periodic (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun ⟨e, h, p⟩ => by
  obtain rfl := only h
  obtain ⟨n, hn⟩ := p two
  have hn := (power_two n).symm.trans ((power_val two n).symm.trans (congrArg Subtype.val hn))
  have : (2 : ℝ) ^ (n + 1) = 1 := Hypercomplex.real_injective (hn.trans (one_smul ℝ _).symm)
  exact absurd this (one_lt_pow₀ one_lt_two n.succ_ne_zero).ne'

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun h => two_one ((neutral two).1.symm.trans
  ((congrArg (op two) (neutral one).1.symm).trans ((h one two).trans (neutral one).1)))

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun h => two_one ((neutral two).2.symm.trans
  ((congrArg (op · two) (neutral one).1.symm).trans ((h one two).trans (neutral one).1)))

theorem well_defined :
    Binary.WellDefined (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  by
  rintro a b c d rfl rfl; rfl

theorem left_unar :
    ¬ Binary.LeftUnar (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun h => two_one ((neutral two).2.symm.trans ((h one two one).trans (neutral one).1))

theorem right_unar :
    ¬ Binary.RightUnar (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun h => two_one ((neutral two).1.symm.trans ((h one two one).trans (neutral one).1))

theorem left_zero :
    ¬ Binary.LeftZero (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun h => two_one ((neutral two).2.symm.trans (h one two))

theorem right_zero :
    ¬ Binary.RightZero (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun h => two_one ((neutral two).1.symm.trans (h two one))

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun h => two_two <| by
  have : op two (op one one) = op (op two one) (op two one) := h two one one
  rwa [(neutral one).1, (neutral two).1, eq_comm] at this

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun h => two_two <| by
  have : op (op one one) two = op (op one two) (op one two) := h two one one
  rwa [(neutral one).1, (neutral two).2, eq_comm] at this

theorem power_associative :
    Binary.PowerAssociative (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun a m n => Subtype.ext <| by
  show (Binary.power op a m).1 * (Binary.power op a n).1 = (Binary.power op a (m + n + 1)).1
  rw [power_val, power_val, power_val]; exact Hypercomplex.powerAssociative a.1 m n

theorem moufang :
    Binary.Moufang (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun a b c => Subtype.ext (Octonion.moufang a.1 b.1 c.1)

theorem left_alternative :
    Binary.LeftAlternative (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun a b => Subtype.ext (Octonion.leftAlternative a.1 b.1)

theorem right_alternative :
    Binary.RightAlternative (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun a b => Subtype.ext (Octonion.rightAlternative a.1 b.1)

theorem left_semimedial :
    ¬ Binary.LeftSemimedial (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun h => Octonion.iij (congrArg Subtype.val (h i j one))

theorem right_semimedial :
    ¬ Binary.RightSemimedial (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun h => Octonion.jii (congrArg Subtype.val (h i one j))

theorem medial :
    ¬ Binary.Medial (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun h => Octonion.iij (congrArg Subtype.val (h i i j one))

theorem jordan_identity :
    Binary.JordanIdentity (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun a b =>
  Subtype.ext (Hypercomplex.jordanIdentity Octonion.flexible a.1 b.1)

theorem central :
    ¬ Binary.Central (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun h => two_one <| by
  have : op (op two one) (op one one) = one := h two one one
  rwa [(neutral one).1, (neutral two).1, (neutral two).1] at this

theorem left_divisible :
    Binary.LeftDivisible (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun a b => ⟨op b (inv a),
  Subtype.ext (Hypercomplex.div_mul Octonion.rightAlternative a.2 b.1), fun y h => Subtype.ext <| by
    rw [← h]; exact (Hypercomplex.mul_div Octonion.rightAlternative a.2 y.1).symm⟩

theorem right_divisible :
    Binary.RightDivisible (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  fun a b => ⟨op (inv a) b,
  Subtype.ext (Hypercomplex.mul_div_left Octonion.leftAlternative a.2 b.1), fun y h => Subtype.ext <| by
    rw [← h]; exact (Hypercomplex.div_mul_left Octonion.leftAlternative a.2 y.1).symm⟩

theorem centerless :
    ¬ Binary.Centerless (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  Binary.not_centerless (z := two) neutral
  (fun a => Subtype.ext ((Hypercomplex.scale_left 2 1 a.1).trans (by
    rw [one_mul]; exact ((Hypercomplex.scale_right 2 a.1 1).trans (by rw [mul_one])).symm))) two_one

theorem torsion_free :
    ¬ Binary.TorsionFree (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  Repeats.torsion (e := ⟨1, one_ne_zero⟩) ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ 1 (fun a => ⟨Subtype.ext (mul_one a.1), Subtype.ext (one_mul a.1)⟩)
    (Subtype.ext (by show (-1 : Odbas.Octonion) * -1 = 1; rw [neg_mul_neg, one_mul])) fun h => Torsion.minus_ne (R := Odbas.Octonion) (fun h => by
      have h : (2 : ℝ) • (1 : Odbas.Octonion) = 0 := by rw [two_smul]; exact h
      exact (smul_ne_zero two_ne_zero one_ne_zero) h) (congrArg Subtype.val h)

theorem diassociative :
    Binary.Diassociative (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  Hypercomplex.artin_part Octonion.leftAlternative Octonion.rightAlternative Octonion.moufang
    Subtype.val Subtype.val_injective fun _ _ => rfl

theorem inverse_property :
    Binary.InverseProperty (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  ⟨one, neutral, fun a => ⟨inv a, ⟨Subtype.ext (Hypercomplex.mul_inv a.2), Subtype.ext (Hypercomplex.inv_mul a.2)⟩,
    fun b => ⟨Subtype.ext (Octonion.inv_left a.2 b.1), Subtype.ext (Octonion.inv_right a.2 b.1)⟩⟩⟩

theorem radicable :
    Binary.Radicable (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  Radicable.nonzero_octonion

theorem rigid :
    ¬ Binary.Rigid (fun a b => ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩ : {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0} → {a : Odbas.Octonion // a ≠ 0}) :=
  Symmetries.octonion_nonzero

end binary.octonion_nonzero.mul
