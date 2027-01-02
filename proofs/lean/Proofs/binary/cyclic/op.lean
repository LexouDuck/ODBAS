import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Odbas.Finite
import Odbas.Generic
import Odbas.Radicable
import Odbas.Towers

/-! (Cₙ, ·): addition modulo n -/

namespace binary.cyclic.op
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· + ·) : ZMod n → ZMod n → ZMod n) := Generic.add_closed

theorem unital : Binary.Unital ((· + ·) : ZMod n → ZMod n → ZMod n) := Generic.add_unital

theorem inversible : Binary.Inversible ((· + ·) : ZMod n → ZMod n → ZMod n) :=
  Generic.add_inversible

theorem left_cancellative : Binary.LeftCancellative ((· + ·) : ZMod n → ZMod n → ZMod n) :=
  Generic.add_left_cancellative

theorem associative : Binary.Associative ((· + ·) : ZMod n → ZMod n → ZMod n) :=
  Generic.add_associative

theorem commutative : Binary.Commutative ((· + ·) : ZMod n → ZMod n → ZMod n) :=
  Generic.add_commutative

theorem left_absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAbsorbant ((· + ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem idempotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Idempotent ((· + ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem unipotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Unipotent ((· + ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem left_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZeropotent ((· + ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem well_defined : Binary.WellDefined ((· + ·) : ZMod n → ZMod n → ZMod n) :=
  Generic.add_wellDefined

theorem left_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftUnar ((· + ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem left_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAutodistributive ((· + ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem periodic : Binary.Periodic ((· + ·) : ZMod n → ZMod n → ZMod n) := Finite.add_periodic

theorem simple : ¬ ∀ (n : ℕ) [NeZero n], Binary.Simple ((· + ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => Towers.not_simple_of (e := (0 : ZMod 4)) (a := 2) (b := 1) (N := fun x => x = 0 ∨ x = 2) (by decide) (by decide) (.inr rfl) (by decide) (by decide) (h 4)

theorem radicable : ¬ ∀ (n : ℕ) [NeZero n], Binary.Radicable ((· + ·) : ZMod n → ZMod n → ZMod n) :=
  fun h => Radicable.not_square (a := (1 : ZMod 2)) (by decide) (h 2)

end binary.cyclic.op
