import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Torsion

/-! (ℤ/nℤ, ×) -/

namespace binary.zmod.mul
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· * ·) : ZMod n → ZMod n → ZMod n) := Generic.mul_closed

theorem unital : Binary.Unital ((· * ·) : ZMod n → ZMod n → ZMod n) := Generic.mul_unital

theorem left_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftInversible ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem right_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightInversible ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem left_cancellative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftCancellative ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem right_cancellative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightCancellative ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem associative : Binary.Associative ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  Generic.mul_associative

theorem commutative : Binary.Commutative ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  Generic.mul_commutative

theorem absorbant : Binary.Absorbant ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  Generic.mul_absorbant

theorem idempotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Idempotent ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem unipotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Unipotent ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem left_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZeropotent ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem right_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightZeropotent ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem well_defined : Binary.WellDefined ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  Generic.mul_wellDefined

theorem left_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftUnar ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem right_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightUnar ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem left_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAutodistributive ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem right_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAutodistributive ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem regular : ¬ ∀ (n : ℕ) [NeZero n], Binary.Regular ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 4) (by decide)

theorem torsion_free :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.TorsionFree ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => Torsion.minus (R := ZMod 3) (by decide) (h 3)

theorem radicable : ¬ ∀ (n : ℕ) [NeZero n], Binary.Radicable ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => Radicable.not_square (a := (2 : ZMod 3)) (by decide) (h 3)

theorem rigid : ¬ ∀ (n : ℕ) [NeZero n], Binary.Rigid ((· * ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => Symmetries.not_rigid (· ^ 3) (by decide) (by decide) (a := (2 : ZMod 5)) (by decide) (h 5)

end binary.zmod.mul
