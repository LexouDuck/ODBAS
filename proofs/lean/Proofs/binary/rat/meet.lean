import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Odbas.Lattices
import Odbas.Generic

/-! (ℚ, ∧) -/

namespace binary.rat.meet
open Odbas

theorem closed : Binary.Closed ((· ⊓ ·) : ℚ → ℚ → ℚ) := Lattices.meet_closed

theorem right_unital : ¬ Binary.RightUnital ((· ⊓ ·) : ℚ → ℚ → ℚ) :=
  Lattices.meet_not_rightUnital

theorem weakly_inversible : ¬ Binary.WeaklyInversible ((· ⊓ ·) : ℚ → ℚ → ℚ) :=
  Lattices.meet_not_weaklyInversible

theorem left_cancellative : ¬ Binary.LeftCancellative ((· ⊓ ·) : ℚ → ℚ → ℚ) :=
  Lattices.meet_not_leftCancellative

theorem associative : Binary.Associative ((· ⊓ ·) : ℚ → ℚ → ℚ) := Lattices.meet_associative

theorem commutative : Binary.Commutative ((· ⊓ ·) : ℚ → ℚ → ℚ) := Lattices.meet_commutative

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· ⊓ ·) : ℚ → ℚ → ℚ) :=
  Lattices.meet_not_leftAbsorbant

theorem idempotent : Binary.Idempotent ((· ⊓ ·) : ℚ → ℚ → ℚ) := Lattices.meet_idempotent

theorem unipotent : ¬ Binary.Unipotent ((· ⊓ ·) : ℚ → ℚ → ℚ) := Lattices.meet_not_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· ⊓ ·) : ℚ → ℚ → ℚ) :=
  Lattices.meet_not_leftZeropotent

theorem well_defined : Binary.WellDefined ((· ⊓ ·) : ℚ → ℚ → ℚ) := Lattices.meet_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· ⊓ ·) : ℚ → ℚ → ℚ) := Lattices.meet_not_leftUnar

end binary.rat.meet
