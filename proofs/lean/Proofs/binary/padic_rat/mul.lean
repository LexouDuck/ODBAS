import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.ExceptZero
import Odbas.Generic
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Torsion

/-! (ℚₚ, ×), partly from the first drafts of these proofs -/

namespace binary.padic_rat.mul
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· * ·) : Padic p → Padic p → Padic p) := Generic.mul_closed

theorem unital : Binary.Unital ((· * ·) : Padic p → Padic p → Padic p) := Generic.mul_unital

theorem left_inversible : ¬ Binary.LeftInversible ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_leftInversible

theorem left_inversible_except :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Except.LeftInversible ((· * ·) : Padic p → Padic p → Padic p) 0 :=
  fun _ _ => ExceptZero.mul_leftInversible (fun _ => inv_mul_cancel₀)

theorem right_inversible : ¬ Binary.RightInversible ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_rightInversible

theorem right_inversible_except :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Except.RightInversible ((· * ·) : Padic p → Padic p → Padic p) 0 :=
  fun _ _ => ExceptZero.mul_rightInversible (fun _ => mul_inv_cancel₀)

theorem left_cancellative : ¬ Binary.LeftCancellative ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_leftCancellative

theorem left_cancellative_except :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Except.LeftCancellative ((· * ·) : Padic p → Padic p → Padic p) 0 :=
  fun _ _ => ExceptZero.mul_leftCancellative ExceptZero.ofField

theorem right_cancellative : ¬ Binary.RightCancellative ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_rightCancellative

theorem right_cancellative_except :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Except.RightCancellative ((· * ·) : Padic p → Padic p → Padic p) 0 :=
  fun _ _ => ExceptZero.mul_rightCancellative ExceptZero.ofField

theorem associative : Binary.Associative ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_associative

theorem commutative : Binary.Commutative ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_commutative

theorem absorbant : Binary.Absorbant ((· * ·) : Padic p → Padic p → Padic p) := by
  use 0
  intro x
  constructor
  · exact mul_zero x
  · exact zero_mul x

theorem idempotent : ¬ Binary.Idempotent ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_idempotent (x := 2) (by norm_num)

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_leftZeropotent

theorem right_zeropotent : ¬ Binary.RightZeropotent ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_rightZeropotent

theorem well_defined : Binary.WellDefined ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_leftUnar

theorem right_unar : ¬ Binary.RightUnar ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_rightUnar

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_leftAutodistributive (x := 2) (by norm_num)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_not_rightAutodistributive (x := 2) (by norm_num)

theorem uniquely_regular : Binary.UniquelyRegular ((· * ·) : Padic p → Padic p → Padic p) :=
  Generic.mul_uniquelyRegular

theorem left_divisible_except :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Except.LeftDivisible ((· * ·) : Padic p → Padic p → Padic p) 0 :=
  fun _ _ => ExceptZero.mul_leftDivisible ExceptZero.ofField

theorem right_divisible_except :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Except.RightDivisible ((· * ·) : Padic p → Padic p → Padic p) 0 :=
  fun _ _ => ExceptZero.mul_rightDivisible ExceptZero.ofField

theorem inversible_except :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Except.Inversible ((· * ·) : Padic p → Padic p → Padic p) 0 :=
  fun _ _ => ExceptZero.mul_inversible (fun _ => mul_inv_cancel₀) (fun _ => inv_mul_cancel₀)

theorem weakly_inversible_except :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Except.WeaklyInversible ((· * ·) : Padic p → Padic p → Padic p) 0 :=
  fun _ _ => ExceptZero.mul_weaklyInversible (fun _ => mul_inv_cancel₀) (fun _ => inv_mul_cancel₀)

theorem torsion_free :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Binary.TorsionFree ((· * ·) : Padic p → Padic p → Padic p) :=
  fun p _ => Torsion.minus (R := Padic p) (Torsion.minus_ne (by rw [one_add_one_eq_two]; exact two_ne_zero))

theorem radicable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Binary.Radicable ((· * ·) : Padic p → Padic p → Padic p) :=
  fun p _ => Radicable.not_square (a := (p : ℚ_[p])) (Radicable.padic p)

theorem rigid : ∀ (p : ℕ) [Fact p.Prime], ¬ Binary.Rigid ((· * ·) : Padic p → Padic p → Padic p) :=
  fun p _ => Symmetries.not_rigid (·⁻¹) inv_inv mul_inv (a := 2) fun h => by
    have h := congrArg (· * (2 : ℚ_[p])) h
    have h : (1 : ℚ_[p]) = 2 * 2 := (inv_mul_cancel₀ two_ne_zero).symm.trans h
    have h : ((1 : ℕ) : ℚ_[p]) = ((4 : ℕ) : ℚ_[p]) := by push_cast; rw [h]; norm_num
    exact absurd (Nat.cast_injective h) (by decide)

end binary.padic_rat.mul
