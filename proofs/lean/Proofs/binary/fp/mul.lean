import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.ExceptZero
import Odbas.Generic
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Torsion

/-! (𝔽ₚ, ×) -/

namespace binary.fp.mul
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· * ·) : ZMod p → ZMod p → ZMod p) := Generic.mul_closed

theorem unital : Binary.Unital ((· * ·) : ZMod p → ZMod p → ZMod p) := Generic.mul_unital

theorem left_inversible : ¬ Binary.LeftInversible ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_not_leftInversible

theorem left_inversible_except :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Except.LeftInversible ((· * ·) : ZMod p → ZMod p → ZMod p) 0 :=
  fun _ _ => ExceptZero.mul_leftInversible (fun _ => inv_mul_cancel₀)

theorem right_inversible : ¬ Binary.RightInversible ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_not_rightInversible

theorem right_inversible_except :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Except.RightInversible ((· * ·) : ZMod p → ZMod p → ZMod p) 0 :=
  fun _ _ => ExceptZero.mul_rightInversible (fun _ => mul_inv_cancel₀)

theorem left_cancellative : ¬ Binary.LeftCancellative ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_not_leftCancellative

theorem left_cancellative_except :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Except.LeftCancellative ((· * ·) : ZMod p → ZMod p → ZMod p) 0 :=
  fun _ _ => ExceptZero.mul_leftCancellative ExceptZero.ofField

theorem right_cancellative : ¬ Binary.RightCancellative ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_not_rightCancellative

theorem right_cancellative_except :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Except.RightCancellative ((· * ·) : ZMod p → ZMod p → ZMod p) 0 :=
  fun _ _ => ExceptZero.mul_rightCancellative ExceptZero.ofField

theorem associative : Binary.Associative ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_associative

theorem commutative : Binary.Commutative ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_commutative

theorem absorbant : Binary.Absorbant ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_absorbant

theorem idempotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Idempotent ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_not_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_not_leftZeropotent

theorem right_zeropotent : ¬ Binary.RightZeropotent ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_not_rightZeropotent

theorem well_defined : Binary.WellDefined ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_not_leftUnar

theorem right_unar : ¬ Binary.RightUnar ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_not_rightUnar

theorem left_autodistributive :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftAutodistributive ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem right_autodistributive :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.RightAutodistributive ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem uniquely_regular : Binary.UniquelyRegular ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.mul_uniquelyRegular

theorem left_divisible_except :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Except.LeftDivisible ((· * ·) : ZMod p → ZMod p → ZMod p) 0 :=
  fun _ _ => ExceptZero.mul_leftDivisible ExceptZero.ofField

theorem right_divisible_except :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Except.RightDivisible ((· * ·) : ZMod p → ZMod p → ZMod p) 0 :=
  fun _ _ => ExceptZero.mul_rightDivisible ExceptZero.ofField

theorem inversible_except :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Except.Inversible ((· * ·) : ZMod p → ZMod p → ZMod p) 0 :=
  fun _ _ => ExceptZero.mul_inversible (fun _ => mul_inv_cancel₀) (fun _ => inv_mul_cancel₀)

theorem weakly_inversible_except :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Except.WeaklyInversible ((· * ·) : ZMod p → ZMod p → ZMod p) 0 :=
  fun _ _ => ExceptZero.mul_weaklyInversible (fun _ => mul_inv_cancel₀) (fun _ => inv_mul_cancel₀)

theorem torsion_free :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.TorsionFree ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => by
    have n : (-1 : ZMod 3) ≠ 1 := by decide
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact Torsion.minus n (h 3)

theorem radicable :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Radicable ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => Radicable.not_square (a := (2 : ZMod 3)) (by decide) (h 3)

private instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem rigid : ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Rigid ((· * ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => Symmetries.not_rigid (· ^ 3) (by decide) (by decide) (a := (2 : ZMod 5)) (by decide) (h 5)

end binary.fp.mul
