import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.ExceptZero
import Odbas.Generic
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Torsion

/-! (ℤₚ, ×) -/

namespace binary.padic_int.mul
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.mul_closed

theorem unital : Binary.Unital ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.mul_unital

theorem left_inversible :
    ¬ Binary.LeftInversible ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.mul_not_leftInversible

theorem right_inversible :
    ¬ Binary.RightInversible ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.mul_not_rightInversible

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.mul_not_leftCancellative

theorem left_cancellative_except :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Except.LeftCancellative ((· * ·) : PadicInt p → PadicInt p → PadicInt p) 0 :=
  fun _ _ _ _ _ h _ _ => mul_left_cancel₀ h

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.mul_not_rightCancellative

theorem right_cancellative_except :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Except.RightCancellative ((· * ·) : PadicInt p → PadicInt p → PadicInt p) 0 :=
  fun _ _ _ _ _ h _ _ => mul_right_cancel₀ h

theorem associative : Binary.Associative ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.mul_associative

theorem commutative : Binary.Commutative ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.mul_commutative

theorem absorbant : Binary.Absorbant ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.mul_absorbant

theorem idempotent : ¬ Binary.Idempotent ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.mul_not_idempotent (x := 2) (by norm_num)

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.mul_not_unipotent

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.mul_not_leftZeropotent

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.mul_not_rightZeropotent

theorem well_defined : Binary.WellDefined ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.mul_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.mul_not_leftUnar

theorem right_unar : ¬ Binary.RightUnar ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.mul_not_rightUnar

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.mul_not_leftAutodistributive (x := 2) (by norm_num)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.mul_not_rightAutodistributive (x := 2) (by norm_num)

theorem regular : ¬ Binary.Regular ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  fun h => by
  obtain ⟨x, hx⟩ := h p
  have p0 : (p : PadicInt p) ≠ 0 := NeZero.ne _
  have e : (p : PadicInt p) * x = 1 := mul_right_cancel₀ p0 (hx.trans (one_mul _).symm)
  exact PadicInt.p_nonunit (IsUnit.of_mul_eq_one x e)

theorem torsion_free :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Binary.TorsionFree ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  fun p _ => Torsion.minus (R := PadicInt p) (Torsion.minus_ne (by rw [one_add_one_eq_two]; exact two_ne_zero))

theorem radicable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Binary.Radicable ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  fun p _ => Radicable.not_square (a := (p : ℤ_[p])) fun x h => Radicable.padic p x (by exact_mod_cast congrArg (fun y : ℤ_[p] => (y : ℚ_[p])) h)

private theorem valuation {p : ℕ} [Fact p.Prime] (n : ℕ) (x : ℤ_[p]) : ((-1) ^ n * x).valuation = x.valuation := by
  rcases neg_one_pow_eq_or ℤ_[p] n with h | h
  · rw [h, one_mul]
  · by_cases hx : x = 0
    · simp [hx]
    · have e : x = -1 * (-1 * x) := by ring
      have n0 : (-1 : ℤ_[p]) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      rw [h, PadicInt.valuation_mul n0 hx]
      have := PadicInt.valuation_mul n0 n0
      rw [neg_mul_neg, one_mul, PadicInt.valuation_one] at this
      omega

theorem rigid :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Binary.Rigid ((· * ·) : PadicInt p → PadicInt p → PadicInt p) :=
  fun p _ => Symmetries.not_rigid (fun x => (-1) ^ x.valuation * x) (fun x => by
    rw [valuation, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]) (fun x y => by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [PadicInt.valuation_mul hx hy, pow_add]; ring) (a := (p : ℤ_[p])) fun h => by
    rw [PadicInt.valuation_p, pow_one, neg_one_mul] at h
    have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero
    have h := eq_neg_iff_add_eq_zero.mp h.symm
    rw [← two_mul] at h
    exact (mul_ne_zero two_ne_zero p0) h

end binary.padic_int.mul
