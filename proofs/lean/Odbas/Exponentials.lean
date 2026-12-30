import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.PartialUnary

/-! What holds for a power bˣ, and for the logarithm that undoes it, whether they are defined for all
numbers or only for some of them. The five number sets only differ by which ones these are. -/

set_option linter.unusedSectionVars false

namespace Odbas
open PartialUnary

/-- `E x y` says that bˣ is defined, and is y. -/
structure Exponential {K : Type*} [Semiring K] [LinearOrder K] (E : K → K → Prop) (b : K) : Prop where
  two_le : 2 ≤ b
  one {a x y : K} : E a x → E a y → x = y
  climbs {a c x y : K} : E a x → E c y → a < c → x < y
  pos {a x : K} : E a x → 0 < x
  above {a x : K} : E a x → a < x
  at_zero : E 0 1
  at_one : E 1 b
  at_two : E 2 (b * b)
  at_four : E 4 (b * b * (b * b))

namespace Exponential
variable {K : Type*} [Semiring K] [LinearOrder K] [IsStrictOrderedRing K] {E : K → K → Prop} {b : K}

section
variable (e : Exponential E b)
include e

theorem one_lt : 1 < b := lt_of_lt_of_le one_lt_two e.two_le
theorem back {a c x : K} (h : E a x) (k : E c x) : a = c := by
  rcases lt_trichotomy a c with l | l | l
  · exact absurd (e.climbs h k l) (lt_irrefl _)
  · exact l
  · exact absurd (e.climbs k h l) (lt_irrefl _)
theorem lt_iff {a c x y : K} (h : E a x) (k : E c y) : a < c ↔ x < y := by
  refine ⟨e.climbs h k, fun l => ?_⟩
  by_contra n
  rcases (not_lt.mp n).eq_or_lt with rfl | n
  · exact l.ne (e.one h k)
  · exact l.not_gt (e.climbs k h n)
theorem le_iff {a c x y : K} (h : E a x) (k : E c y) : a ≤ c ↔ x ≤ y := by
  rw [← not_lt, ← not_lt, e.lt_iff k h]

/-! ### The power -/

theorem wellDefined : WellDefined E := by rintro a _ x y rfl; exact e.one
theorem antiIdentity : AntiIdentity E := fun _ h => (e.above h).false
theorem not_identity : ¬ Identity E := fun h => e.antiIdentity 0 (h 0)
theorem not_hasFixedPoint : ¬ HasFixedPoint E := fun ⟨x, h⟩ => e.antiIdentity x h
theorem not_involutive : ¬ Involutive E := fun h => by
  obtain ⟨x, _, k⟩ := h 0; exact (e.pos k).false
theorem not_constant : ¬ Constant E := fun h => e.one_lt.ne (e.one ((h 0 1 1).mp e.at_zero) e.at_one)
theorem not_idempotent : ¬ Idempotent E := fun h => by
  obtain ⟨y, k, l⟩ := (h 0 1).mpr e.at_zero
  rw [e.one k e.at_zero] at l; exact e.antiIdentity 1 l
theorem not_unipotent : ¬ Unipotent E := fun h => by
  obtain ⟨y, k, l⟩ := (h 0 1 b).mp ⟨1, e.at_zero, e.at_one⟩
  rw [e.one k e.at_one] at l; exact e.antiIdentity b l
/-- Nothing gives 0, so that one never comes back to it. -/
theorem not_potent : ¬ Potent E := fun h => by
  obtain ⟨n, h⟩ := h 0
  obtain ⟨z, ⟨w, _, k⟩, l⟩ := (h 1).mpr e.at_zero
  rw [e.back l e.at_zero] at k; exact (e.pos k).false
theorem injective : Injective E := fun _ _ _ => e.back
theorem not_surjective : ¬ Surjective E := fun h => by obtain ⟨_, h⟩ := h 0; exact (e.pos h).false
theorem increasing : Increasing E := fun _ _ _ _ h k => (e.le_iff h k).mp
theorem strictlyIncreasing : StrictlyIncreasing E := fun _ _ _ _ => e.climbs
theorem not_decreasing : ¬ Decreasing E := fun h =>
  (h _ _ _ _ e.at_zero e.at_one zero_le_one).not_gt e.one_lt
theorem not_strictlyDecreasing : ¬ StrictlyDecreasing E := fun h =>
  (h _ _ _ _ e.at_zero e.at_one zero_lt_one).not_gt e.one_lt
theorem not_periodic : ¬ Periodic E := fun ⟨p, p0, h⟩ => p0 <| by
  have := e.back ((h 0 1).mp e.at_zero) e.at_zero; rwa [zero_add] at this
theorem not_additive : ¬ Additive E := fun h => by
  have := h _ _ _ _ e.at_zero e.at_zero
  rw [add_zero] at this; exact (e.one this e.at_zero).not_gt (lt_add_one 1)
theorem not_multiplicative : ¬ Multiplicative E := fun h => by
  have := h _ _ _ _ e.at_zero e.at_one
  rw [zero_mul, one_mul] at this; exact e.one_lt.ne (e.one e.at_zero this)
theorem not_subadditive : ¬ Subadditive E := fun h => by
  obtain ⟨v, k, l⟩ := h _ _ _ _ e.at_two e.at_two
  rw [two_add_two_eq_four] at k
  rw [e.one k e.at_four, ← two_mul] at l
  have p : 0 < b * b := e.pos e.at_two
  have : 2 < b * b := (one_lt_two.trans_le e.two_le |> fun h => lt_of_le_of_lt e.two_le (lt_mul_of_one_lt_left (zero_lt_one.trans h) h))
  exact l.not_gt (mul_lt_mul_of_pos_right this p)
end

/-! ### The logarithm -/

namespace Log
variable {L : K → K → Prop} (e : Exponential (fun x a => L a x) b)
include e

theorem wellDefined : WellDefined L := by rintro a _ x y rfl h k; exact e.back h k
theorem not_closed : ¬ Closed L := fun h => by obtain ⟨_, h⟩ := h 0; exact (e.pos h).false
theorem antiIdentity : AntiIdentity L := e.antiIdentity
theorem not_identity : ¬ Identity L := fun h => e.antiIdentity 0 (h 0)
theorem not_hasFixedPoint : ¬ HasFixedPoint L := e.not_hasFixedPoint
theorem not_involutive : ¬ Involutive L := fun h => by obtain ⟨x, k, _⟩ := h 0; exact (e.pos k).false
theorem not_constant : ¬ Constant L := fun h => (e.pos ((h 1 0 0).mp e.at_zero)).false
/-- The logarithm of 1 is 0, that has none. -/
theorem not_idempotent : ¬ Idempotent L := fun h => by
  obtain ⟨y, k, l⟩ := (h 1 0).mpr e.at_zero
  rw [e.back k e.at_zero] at l; exact (e.pos l).false
theorem not_unipotent : ¬ Unipotent L := fun h => by
  obtain ⟨y, k, _⟩ := (h b 0 0).mp ⟨1, e.at_one, e.at_zero⟩; exact (e.pos k).false
theorem not_potent : ¬ Potent L := fun h => by
  obtain ⟨n, h⟩ := h 1
  have : ∀ n x, ¬ Power L 1 (n + 2) x := fun n => by
    induction n with
    | zero =>
      rintro x ⟨y, ⟨z, rfl, k⟩, l⟩
      rw [e.back k e.at_zero] at l; exact (e.pos l).false
    | succ n ih => rintro x ⟨y, k, _⟩; exact ih y k
  exact this n 0 ((h 0).mpr e.at_zero)
theorem injective : Injective L := fun _ _ _ => e.one
theorem increasing : Increasing L := fun _ _ _ _ h k => (e.le_iff h k).mpr
theorem strictlyIncreasing : StrictlyIncreasing L := fun _ _ _ _ h k => (e.lt_iff h k).mpr
theorem not_decreasing : ¬ Decreasing L := fun h =>
  (h _ _ _ _ e.at_zero e.at_one e.one_lt.le).not_gt zero_lt_one
theorem not_strictlyDecreasing : ¬ StrictlyDecreasing L := fun h =>
  (h _ _ _ _ e.at_zero e.at_one e.one_lt).not_gt zero_lt_one
theorem not_periodic : ¬ Periodic L := fun ⟨p, p0, h⟩ => p0 <| by
  have := e.one ((h 1 0).mp e.at_zero) e.at_zero; exact add_left_cancel (this.trans (add_zero 1).symm)
/-- The logarithm of 1 + 1 is not that of 1. -/
theorem not_additive : ¬ Additive L := fun h => by
  have := h _ _ _ _ e.at_zero e.at_zero
  rw [add_zero, one_add_one_eq_two] at this; exact one_lt_two.ne (e.one e.at_zero this)
theorem not_multiplicative : ¬ Multiplicative L := fun h => by
  have := h _ _ _ _ e.at_zero e.at_one
  rw [zero_mul, one_mul] at this; exact zero_ne_one (e.back this e.at_one)
theorem not_subadditive : ¬ Subadditive L := fun h => by
  obtain ⟨v, k, l⟩ := h _ _ _ _ e.at_zero e.at_zero
  rw [one_add_one_eq_two] at k
  rw [add_zero] at l
  exact l.not_gt ((e.lt_iff e.at_zero k).mpr one_lt_two)
end Log

/-! ### With negative numbers, and with fractions -/

section
variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {b : K}
theorem not_even {E : K → K → Prop} (e : Exponential E b) : ¬ Even E := fun h => by
  have := e.back (h _ _ e.at_one) e.at_one
  linarith [zero_lt_one' K]
theorem not_odd {E : K → K → Prop} (e : Exponential E b) : ¬ Odd E := fun h => by
  have := e.pos (h _ _ e.at_one); linarith [e.one_lt, zero_lt_one' K]
variable {L : K → K → Prop} (e : Exponential (fun x a => L a x) b)
include e
theorem Log.not_even : ¬ Even L := fun h => by
  have := e.pos (h _ _ e.at_zero); linarith [zero_lt_one' K]
theorem Log.not_odd : ¬ Odd L := fun h => by
  have := e.pos (h _ _ e.at_zero); linarith [zero_lt_one' K]
end

/-- The middle of 1 and b² is over b, so its logarithm is over 1, the middle of those of 1 and b². -/
theorem Log.not_convex {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {b : K} {L : K → K → Prop}
    (e : Exponential (fun x a => L a x) b) : ¬ Convex L := fun h => by
  obtain ⟨v, k, l⟩ := h _ _ (1 / 2) _ _ e.at_zero e.at_two (by norm_num)
  have : b < 1 / 2 * 1 + (1 - 1 / 2) * (b * b) := by nlinarith [e.one_lt]
  have := (e.lt_iff e.at_one k).mpr this
  linarith

end Exponential

/-! ### Whole numbers -/

namespace Exponential
theorem nat {b : ℕ} (h : 2 ≤ b) : Exponential (fun x a : ℕ => b ^ x = a) b where
  two_le := h
  one h k := h.symm.trans k
  climbs := by rintro a c _ _ rfl rfl l; exact Nat.pow_lt_pow_right h l
  pos := by rintro a _ rfl; exact Nat.pow_pos (by omega)
  above := by rintro a _ rfl; exact Nat.lt_pow_self h
  at_zero := pow_zero b
  at_one := pow_one b
  at_two := by ring
  at_four := by ring

theorem int {b : ℤ} (h : 2 ≤ b) : Exponential (fun x a : ℤ => 0 ≤ x ∧ b ^ x.natAbs = a) b where
  two_le := h
  one h k := h.2.symm.trans k.2
  climbs := by rintro a c _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ l; exact pow_lt_pow_right₀ (by omega) (by omega)
  pos := by rintro a _ ⟨_, rfl⟩; exact pow_pos (by omega) _
  above := by
    rintro a _ ⟨p, rfl⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le p
    obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b by omega)
    rw [Int.natAbs_natCast]; exact_mod_cast Nat.lt_pow_self (by omega : 1 < c)
  at_zero := ⟨le_rfl, by simp⟩
  at_one := ⟨by omega, by simp⟩
  at_two := ⟨by omega, by show b ^ 2 = _; ring⟩
  at_four := ⟨by omega, by show b ^ 4 = _; ring⟩

end Exponential
end Odbas
