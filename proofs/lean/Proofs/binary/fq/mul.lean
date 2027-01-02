import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.ExceptZero
import Odbas.Generic
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Torsion

/-! (𝔽_q, ×) -/

namespace binary.fq.mul
open Odbas
variable (F : Type) [Field F] [Finite F]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· * ·) : F → F → F) := Generic.mul_closed

theorem unital : Binary.Unital ((· * ·) : F → F → F) := Generic.mul_unital

theorem left_inversible : ¬ Binary.LeftInversible ((· * ·) : F → F → F) :=
  Generic.mul_not_leftInversible

theorem left_inversible_except :
    ∀ (F : Type) [Field F] [Finite F], Binary.Except.LeftInversible ((· * ·) : F → F → F) 0 :=
  fun _ _ _ => ExceptZero.mul_leftInversible (fun _ => inv_mul_cancel₀)

theorem right_inversible : ¬ Binary.RightInversible ((· * ·) : F → F → F) :=
  Generic.mul_not_rightInversible

theorem right_inversible_except :
    ∀ (F : Type) [Field F] [Finite F], Binary.Except.RightInversible ((· * ·) : F → F → F) 0 :=
  fun _ _ _ => ExceptZero.mul_rightInversible (fun _ => mul_inv_cancel₀)

theorem left_cancellative : ¬ Binary.LeftCancellative ((· * ·) : F → F → F) :=
  Generic.mul_not_leftCancellative

theorem left_cancellative_except :
    ∀ (F : Type) [Field F] [Finite F], Binary.Except.LeftCancellative ((· * ·) : F → F → F) 0 :=
  fun _ _ _ => ExceptZero.mul_leftCancellative ExceptZero.ofField

theorem right_cancellative : ¬ Binary.RightCancellative ((· * ·) : F → F → F) :=
  Generic.mul_not_rightCancellative

theorem right_cancellative_except :
    ∀ (F : Type) [Field F] [Finite F], Binary.Except.RightCancellative ((· * ·) : F → F → F) 0 :=
  fun _ _ _ => ExceptZero.mul_rightCancellative ExceptZero.ofField

theorem associative : Binary.Associative ((· * ·) : F → F → F) := Generic.mul_associative

theorem commutative : Binary.Commutative ((· * ·) : F → F → F) := Generic.mul_commutative

theorem absorbant : Binary.Absorbant ((· * ·) : F → F → F) := Generic.mul_absorbant

theorem idempotent :
    ¬ ∀ (F : Type) [Field F] [Finite F], Binary.Idempotent ((· * ·) : F → F → F) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance) (by decide)

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : F → F → F) := Generic.mul_not_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· * ·) : F → F → F) :=
  Generic.mul_not_leftZeropotent

theorem right_zeropotent : ¬ Binary.RightZeropotent ((· * ·) : F → F → F) :=
  Generic.mul_not_rightZeropotent

theorem well_defined : Binary.WellDefined ((· * ·) : F → F → F) := Generic.mul_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : F → F → F) := Generic.mul_not_leftUnar

theorem right_unar : ¬ Binary.RightUnar ((· * ·) : F → F → F) := Generic.mul_not_rightUnar

theorem left_autodistributive :
    ¬ ∀ (F : Type) [Field F] [Finite F], Binary.LeftAutodistributive ((· * ·) : F → F → F) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance) (by decide)

theorem right_autodistributive :
    ¬ ∀ (F : Type) [Field F] [Finite F], Binary.RightAutodistributive ((· * ·) : F → F → F) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance) (by decide)

theorem uniquely_regular : Binary.UniquelyRegular ((· * ·) : F → F → F) :=
  Generic.mul_uniquelyRegular

theorem left_divisible_except :
    ∀ (F : Type) [Field F] [Finite F], Binary.Except.LeftDivisible ((· * ·) : F → F → F) 0 :=
  fun _ _ _ => ExceptZero.mul_leftDivisible ExceptZero.ofField

theorem right_divisible_except :
    ∀ (F : Type) [Field F] [Finite F], Binary.Except.RightDivisible ((· * ·) : F → F → F) 0 :=
  fun _ _ _ => ExceptZero.mul_rightDivisible ExceptZero.ofField

theorem inversible_except :
    ∀ (F : Type) [Field F] [Finite F], Binary.Except.Inversible ((· * ·) : F → F → F) 0 :=
  fun _ _ _ => ExceptZero.mul_inversible (fun _ => mul_inv_cancel₀) (fun _ => inv_mul_cancel₀)

theorem weakly_inversible_except :
    ∀ (F : Type) [Field F] [Finite F], Binary.Except.WeaklyInversible ((· * ·) : F → F → F) 0 :=
  fun _ _ _ => ExceptZero.mul_weaklyInversible (fun _ => mul_inv_cancel₀) (fun _ => inv_mul_cancel₀)

theorem torsion_free : ¬ ∀ (F : Type) [Field F] [Finite F], Binary.TorsionFree ((· * ·) : F → F → F) :=
  fun h => by
    have n : (-1 : ZMod 3) ≠ 1 := by decide
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact Torsion.minus n (h (ZMod 3))

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem radicable : ¬ ∀ (F : Type) [Field F] [Finite F], Binary.Radicable ((· * ·) : F → F → F) :=
  fun h => Radicable.not_square (a := (2 : ZMod 3)) (by decide) (h (ZMod 3))

private instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem rigid : ¬ ∀ (F : Type) [Field F] [Finite F], Binary.Rigid ((· * ·) : F → F → F) :=
  fun h => Symmetries.not_rigid (· ^ 3) (by decide) (by decide) (a := (2 : ZMod 5)) (by decide) (h (ZMod 5))

end binary.fq.mul
