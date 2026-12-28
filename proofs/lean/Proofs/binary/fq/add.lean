import Mathlib.Algebra.Field.ZMod
import Odbas.Finite
import Odbas.Generic

/-! (𝔽_q, +) -/

namespace binary.fq.add
open Odbas
variable (F : Type) [Field F] [Finite F]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· + ·) : F → F → F) := Generic.add_closed

theorem unital : Binary.Unital ((· + ·) : F → F → F) := Generic.add_unital

theorem inversible : Binary.Inversible ((· + ·) : F → F → F) := Generic.add_inversible

theorem left_cancellative : Binary.LeftCancellative ((· + ·) : F → F → F) :=
  Generic.add_left_cancellative

theorem associative : Binary.Associative ((· + ·) : F → F → F) := Generic.add_associative

theorem commutative : Binary.Commutative ((· + ·) : F → F → F) := Generic.add_commutative

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· + ·) : F → F → F) :=
  Generic.add_not_leftAbsorbant one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : F → F → F) :=
  Generic.add_not_idempotent one_ne_zero

theorem unipotent : ¬ ∀ (F : Type) [Field F] [Finite F], Binary.Unipotent ((· + ·) : F → F → F) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance) (by decide)

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· + ·) : F → F → F) :=
  Generic.add_not_leftZeropotent one_ne_zero

theorem well_defined : Binary.WellDefined ((· + ·) : F → F → F) := Generic.add_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : F → F → F) :=
  Generic.add_not_leftUnar one_ne_zero

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· + ·) : F → F → F) :=
  Generic.add_not_leftAutodistributive one_ne_zero

theorem periodic : Binary.Periodic ((· + ·) : F → F → F) := Finite.add_periodic

end binary.fq.add
