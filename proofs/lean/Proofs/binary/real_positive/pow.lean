import Mathlib.Tactic.NormNum
import Odbas.NearMisses
import Odbas.Powers
import Odbas.Radicable

/-! (ℝ⁺*, ^) -/

namespace binary.real_positive.pow
open Odbas

private noncomputable abbrev op : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x} := (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x})
/-- (2 ^ m) ^ (2 ^ n) is 2 ^ (m × 2 ^ n). -/
private theorem part : Part.Of op (fun m n : ℕ => m * 2 ^ n) fun n => ⟨2 ^ n, by positivity⟩ where
  injective h := pow_right_injective₀ two_pos (by norm_num) (congrArg Subtype.val h)
  same m n := Subtype.ext (by
    show ((2 : ℝ) ^ m) ^ ((2 : ℝ) ^ n) = 2 ^ (m * 2 ^ n)
    rw [pow_mul, ← Real.rpow_natCast (2 ^ m) (2 ^ n)]; push_cast; rfl)
private def one : {x : ℝ // 0 < x} := ⟨1, one_pos⟩
private def two : {x : ℝ // 0 < x} := ⟨2, two_pos⟩
private theorem one_left (a : {x : ℝ // 0 < x}) : op one a = one := Subtype.ext (Real.one_rpow a.1)
private theorem to_one (a : {x : ℝ // 0 < x}) : op a one = a := Subtype.ext (Real.rpow_one a.1)
private theorem ne : one ≠ two := fun h => by have := congrArg Subtype.val h; norm_num [one, two] at this
private theorem left {a b c : {x : ℝ // 0 < x}} (h : a ≠ one) (e : op a b = op a c) : b = c := Subtype.ext <| by
  have e : a.1 ^ b.1 = a.1 ^ c.1 := congrArg Subtype.val e
  have l : Real.log a.1 ≠ 0 := fun k => h (Subtype.ext (Real.eq_one_of_pos_of_log_eq_zero a.2 k))
  have e := congrArg Real.log e
  rw [Real.log_rpow a.2, Real.log_rpow a.2] at e
  exact mul_right_cancel₀ l e
private theorem right {a b c : {x : ℝ // 0 < x}} (e : op b a = op c a) : b = c := Subtype.ext <| by
  have e : b.1 ^ a.1 = c.1 ^ a.1 := congrArg Subtype.val e
  exact (Real.rpow_left_inj b.2.le c.2.le a.2.ne').mp e
private noncomputable def inv (a : {x : ℝ // 0 < x}) : {x : ℝ // 0 < x} := ⟨a.1⁻¹, inv_pos.mpr a.2⟩
private theorem pow_inv (a b : {x : ℝ // 0 < x}) : op (op b (inv a)) a = b := Subtype.ext <| by
  show (b.1 ^ a.1⁻¹) ^ a.1 = b.1
  rw [← Real.rpow_mul b.2.le, inv_mul_cancel₀ a.2.ne', Real.rpow_one]

theorem associative :
    ¬ Binary.Associative (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.associative part fun h => absurd (h 1 0 1) (by decide)

theorem flexible :
    ¬ Binary.Flexible (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.flexible part fun h => absurd (h 1 0) (by decide)

theorem commutative :
    ¬ Binary.Commutative (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.commutative part fun h => absurd (h 0 1) (by decide)

theorem idempotent :
    ¬ Binary.Idempotent (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.idempotent part fun h => absurd (h 1) (by decide)

theorem unipotent :
    ¬ Binary.Unipotent (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.unipotent part fun h => absurd (h 0 1) (by decide)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.leftZeropotent part fun h => absurd (h 0 1) (by decide)

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.rightZeropotent part fun h => absurd (h 1 1) (by decide)

theorem left_unar :
    ¬ Binary.LeftUnar (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.leftUnar part fun h => absurd (h 1 0 1) (by decide)

theorem right_unar :
    ¬ Binary.RightUnar (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.rightUnar part fun h => absurd (h 0 0 1) (by decide)

theorem left_zero :
    ¬ Binary.LeftZero (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.leftZero part fun h => absurd (h 1 1) (by decide)

theorem right_zero :
    ¬ Binary.RightZero (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.rightZero part fun h => absurd (h 0 1) (by decide)

theorem conservative :
    ¬ Binary.Conservative (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.conservative part fun h => absurd (h 1 1) (by decide)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.leftAutodistributive part fun h => absurd (h 1 0 0) (by decide)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.rightAutodistributive part fun h => absurd (h 1 1 1) (by decide)

theorem left_alternative :
    ¬ Binary.LeftAlternative (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.leftAlternative part fun h => absurd (h 1 2) (by decide)

theorem right_alternative :
    ¬ Binary.RightAlternative (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.rightAlternative part fun h => absurd (h 2 1) (by decide)

theorem moufang :
    ¬ Binary.Moufang (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.moufang part fun h => absurd (h 1 0 0) (by decide)

theorem left_semimedial :
    ¬ Binary.LeftSemimedial (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.leftSemimedial part fun h => absurd (h 1 0 1) (by decide)

theorem right_semimedial :
    ¬ Binary.RightSemimedial (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.rightSemimedial part fun h => absurd (h 1 1 0) (by decide)

theorem medial :
    ¬ Binary.Medial (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.medial part fun h => absurd (h 1 0 1 1) (by decide)

theorem jordan_identity :
    ¬ Binary.JordanIdentity (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.jordanIdentity part fun h => absurd (h 1 0) (by decide)

theorem central :
    ¬ Binary.Central (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.central part fun h => absurd (h 0 1 0) (by decide)

theorem power_associative :
    ¬ Binary.PowerAssociative (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Part.powerAssociative part fun h => absurd (h 1 0 2) (by decide)

theorem closed :
    Binary.Closed (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun _ _ => ⟨_, rfl⟩

theorem well_defined :
    Binary.WellDefined (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  by
  rintro a b c d rfl rfl; rfl

theorem right_unital :
    Binary.RightUnital (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  ⟨one, to_one, fun e h => left (a := two) ne.symm ((h two).trans (to_one two).symm)⟩

theorem left_unital :
    ¬ Binary.LeftUnital (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun ⟨e, h, _⟩ => ne <| by
  have := (h one).symm.trans (to_one e); subst this; exact (one_left two).symm.trans (h two)

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun ⟨e, h, i⟩ => by
  have e1 : e = one := h.elim (fun h => (to_one e).symm.trans (h one)) fun h =>
    left (a := two) ne.symm ((h two).trans (to_one two).symm)
  subst e1
  obtain ⟨b, h1, h2⟩ := i two
  have h1 : (2 : ℝ) ^ b.1 = 1 := congrArg Subtype.val h1
  exact (Real.one_lt_rpow one_lt_two b.2).ne' h1

theorem uniquely_regular :
    Binary.UniquelyRegular (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun a => by
  refine ⟨inv a, ⟨pow_inv a a, ?_⟩, fun x h => ?_⟩
  · have := pow_inv (inv a) (inv a)
    rwa [show inv (inv a) = a from Subtype.ext (inv_inv a.1)] at this
  · by_cases a1 : a = one
    · subst a1
      have k : op (op x one) x = x := h.2
      rw [to_one] at k
      by_cases x1 : x = one
      · subst x1; exact Subtype.ext inv_one.symm
      · exact absurd (left x1 (k.trans (to_one x).symm)) x1
    · have h := h.1
      refine left a1 (right (a := a) (h.trans (pow_inv a a).symm))

theorem left_cancellative :
    ¬ Binary.LeftCancellative (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun h => ne (h one one two ((one_left one).trans (one_left two).symm))

theorem left_cancellative_except :
    Binary.Except.LeftCancellative (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) ⟨1, one_pos⟩ :=
  fun _ _ _ h _ _ e => left h e

theorem left_absorbant :
    Binary.LeftAbsorbant (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  ⟨one, one_left⟩

theorem right_absorbant :
    ¬ Binary.RightAbsorbant (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun ⟨z, h⟩ => by
  have z1 : z = one := (h one).symm.trans (one_left z)
  subst z1; exact ne ((h two).symm.trans (to_one two))

theorem left_divisible :
    Binary.LeftDivisible (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun a b => ⟨op b (inv a), pow_inv a b, fun x h => right (h.trans (pow_inv a b).symm)⟩

theorem right_divisible :
    ¬ Binary.RightDivisible (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h one two; exact ne ((one_left x).symm.trans h)

theorem radicable :
    ¬ Binary.Radicable (fun a b => ⟨a.1 ^ b.1, Real.rpow_pos_of_pos a.2 b.1⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Radicable.not_square (a := ⟨1 / 4, by norm_num⟩) fun x h => Radicable.power_self x.2 (congrArg Subtype.val h)

end binary.real_positive.pow
