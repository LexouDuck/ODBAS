import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Artin
import Odbas.InverseLaw
import Odbas.Radicable
import Odbas.RealSymmetries
import Odbas.Symmetries
import Odbas.Torsion
import Odbas.Towers
import Odbas.UnitOctonions

/-! (𝕊⁷, ×) -/

namespace binary.octonion_unit.mul
open Odbas UnitOctonion

private noncomputable abbrev op (a b : UnitOctonion) : UnitOctonion := a * b
private theorem only {e : UnitOctonion} (h : Binary.Neutral op e) : e = 1 := (neutral e).2.symm.trans (h 1).1
private theorem right_one (a : UnitOctonion) : a * 1 = a := (neutral a).1
private theorem left_one (a : UnitOctonion) : 1 * a = a := (neutral a).2
private theorem power_val (a : UnitOctonion) (n : ℕ) : (Binary.power op a n).1 = Binary.power (· * ·) a.1 n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· * a.1) ih

theorem closed :
    Binary.Closed ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun _ _ => ⟨_, rfl⟩

theorem unital :
    Binary.Unital ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  ⟨1, neutral, fun _ => only⟩

theorem inversible :
    Binary.Inversible ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  ⟨1, neutral, fun a => ⟨inv a, ext (Hypercomplex.mul_inv a.ne_zero),
    ext (Hypercomplex.inv_mul a.ne_zero)⟩⟩

theorem uniquely_regular :
    Binary.UniquelyRegular ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun a => by
  refine ⟨a.inv, ⟨?_, ?_⟩, fun y h => ext ?_⟩
  · show a * a.inv * a = a; rw [mul_inv]; exact (neutral a).2
  · show a.inv * a * a.inv = a.inv; rw [inv_mul]; exact (neutral _).2
  obtain ⟨x, _, u⟩ := Octonion.uniquelyRegular a.1
  exact (u _ ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩).trans
    (u a.inv.1 ⟨by simp only [inv, Hypercomplex.mul_inv a.ne_zero, one_mul],
      by simp only [inv, Hypercomplex.inv_mul a.ne_zero, one_mul]⟩).symm

theorem left_cancellative :
    Binary.LeftCancellative ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun a b c h => ext (mul_left_cancel₀ a.ne_zero (congrArg Subtype.val h))

theorem right_cancellative :
    Binary.RightCancellative ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun a b c h => ext (mul_right_cancel₀ a.ne_zero (congrArg Subtype.val h))

theorem associative :
    ¬ Binary.Associative ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => Octonion.ijl (congrArg Subtype.val (h i j l))

theorem flexible :
    Binary.Flexible ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun a b => ext (Octonion.flexible a.1 b.1)

theorem commutative :
    ¬ Binary.Commutative ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => Octonion.ij (congrArg Subtype.val (h i j))

theorem anticommutative :
    ¬ Binary.Anticommutative ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun ⟨e, h, p⟩ => by
  obtain rfl := only h
  have : i * 1 * (1 * i) = 1 := p i 1
  rw [right_one, left_one] at this; exact ii_one this

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun ⟨e, h, p⟩ => by
  obtain rfl := only h
  obtain ⟨c, ⟨h1, _⟩, h2⟩ := p i
  have : i = c := (neutral i).2.symm.trans ((h2 1).trans (neutral c).1)
  exact ii_one (this ▸ h1)

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun ⟨e, h, p⟩ => by
  obtain rfl := only h
  obtain ⟨c, ⟨h1, _⟩, h2⟩ := p i
  have : i = c := (neutral i).1.symm.trans ((h2 1).trans (neutral c).2)
  exact ii_one (this ▸ h1)

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun ⟨z, h⟩ => i_one (ext (mul_left_cancel₀ z.ne_zero
  (congrArg Subtype.val ((h i).trans (h 1).symm))))

theorem right_absorbant :
    ¬ Binary.RightAbsorbant ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun ⟨z, h⟩ => i_one (ext (mul_right_cancel₀ z.ne_zero
  (congrArg Subtype.val ((h i).trans (h 1).symm))))

theorem idempotent :
    ¬ Binary.Idempotent ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => ii_i (h i)

theorem conservative :
    ¬ Binary.Conservative ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => (h i i).elim ii_i ii_i

theorem unipotent :
    ¬ Binary.Unipotent ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => ii_one ((h i 1).trans (neutral 1).1)

theorem periodic :
    ¬ Binary.Periodic ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun ⟨e, h, p⟩ => by
  obtain rfl := only h
  obtain ⟨n, k⟩ := p tilt
  exact tilt_ne n k

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => i_one ((neutral i).1.symm.trans
  ((congrArg (op i) (neutral 1).1.symm).trans ((h 1 i).trans (neutral 1).1)))

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => i_one ((neutral i).2.symm.trans
  ((congrArg (op · i) (neutral 1).1.symm).trans ((h 1 i).trans (neutral 1).1)))

theorem well_defined :
    Binary.WellDefined ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  by
  rintro a b c d rfl rfl; rfl

theorem left_unar :
    ¬ Binary.LeftUnar ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => i_one ((neutral i).2.symm.trans ((h 1 i 1).trans (neutral 1).1))

theorem right_unar :
    ¬ Binary.RightUnar ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => i_one ((neutral i).1.symm.trans ((h 1 i 1).trans (neutral 1).1))

theorem left_zero :
    ¬ Binary.LeftZero ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => i_one ((neutral i).2.symm.trans (h 1 i))

theorem right_zero :
    ¬ Binary.RightZero ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => i_one ((neutral i).1.symm.trans (h i 1))

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => ii_i <| by
  have : i * (1 * 1) = i * 1 * (i * 1) := h i 1 1
  rwa [right_one, right_one, eq_comm] at this

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => ii_i <| by
  have : 1 * 1 * i = 1 * i * (1 * i) := h i 1 1
  rwa [right_one, left_one, eq_comm] at this

theorem power_associative :
    Binary.PowerAssociative ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun a m n => ext <| by
  show (Binary.power op a m).1 * (Binary.power op a n).1 = (Binary.power op a (m + n + 1)).1
  rw [power_val, power_val, power_val]; exact Hypercomplex.powerAssociative a.1 m n

theorem moufang :
    Binary.Moufang ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun a b c => ext (Octonion.moufang a.1 b.1 c.1)

theorem left_alternative :
    Binary.LeftAlternative ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun a b => ext (Octonion.leftAlternative a.1 b.1)

theorem right_alternative :
    Binary.RightAlternative ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun a b => ext (Octonion.rightAlternative a.1 b.1)

theorem left_semimedial :
    ¬ Binary.LeftSemimedial ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => Octonion.iij (congrArg Subtype.val (h i j 1))

theorem right_semimedial :
    ¬ Binary.RightSemimedial ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => Octonion.jii (congrArg Subtype.val (h i 1 j))

theorem medial :
    ¬ Binary.Medial ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => Octonion.iij (congrArg Subtype.val (h i i j 1))

theorem jordan_identity :
    Binary.JordanIdentity ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun a b =>
  ext (Hypercomplex.jordanIdentity Octonion.flexible a.1 b.1)

theorem central :
    ¬ Binary.Central ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => i_one <| by
  have : i * 1 * (1 * 1) = 1 := h i 1 1
  rwa [right_one, right_one, right_one] at this

theorem left_divisible :
    Binary.LeftDivisible ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun a b => ⟨op b (inv a),
  ext (Hypercomplex.div_mul Octonion.rightAlternative a.ne_zero b.1), fun y h => ext <| by
    rw [← h]; exact (Hypercomplex.mul_div Octonion.rightAlternative a.ne_zero y.1).symm⟩

theorem right_divisible :
    Binary.RightDivisible ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun a b => ⟨op (inv a) b,
  ext (Hypercomplex.mul_div_left Octonion.leftAlternative a.ne_zero b.1), fun y h => ext <| by
    rw [← h]; exact (Hypercomplex.div_mul_left Octonion.leftAlternative a.ne_zero y.1).symm⟩

theorem centerless :
    ¬ Binary.Centerless ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  Binary.not_centerless (z := opposite) neutral (fun a => ext (by
    show -1 * a.1 = a.1 * -1; rw [neg_one_mul, mul_neg_one])) opposite_ne

theorem torsion_free :
    ¬ Binary.TorsionFree ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  Repeats.torsion (e := 1) opposite 1 neutral
    (ext (by show (-1 : Odbas.Octonion) * -1 = 1; rw [neg_mul_neg, one_mul])) opposite_ne

theorem diassociative :
    Binary.Diassociative ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  Hypercomplex.artin_part Octonion.leftAlternative Octonion.rightAlternative Octonion.moufang
    (·.1) (fun _ _ => ext) fun _ _ => rfl

theorem inverse_property :
    Binary.InverseProperty ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  ⟨1, neutral, fun a => ⟨inv a, ⟨ext (Hypercomplex.mul_inv a.ne_zero), ext (Hypercomplex.inv_mul a.ne_zero)⟩,
    fun b => ⟨ext (Octonion.inv_left a.ne_zero b.1), ext (Octonion.inv_right a.ne_zero b.1)⟩⟩⟩

theorem radicable :
    Binary.Radicable ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  Radicable.unit_octonion

theorem rigid :
    ¬ Binary.Rigid ((· * ·) : Odbas.UnitOctonion → Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  Symmetries.octonion_unit

end binary.octonion_unit.mul
