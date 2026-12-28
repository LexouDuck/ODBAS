import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Odbas.Lattices
import Odbas.Generic

/-! (ℚ, min) -/

namespace binary.rat.min
open Odbas

theorem closed : Binary.Closed (min : ℚ → ℚ → ℚ) := Lattices.meet_closed

theorem right_unital : ¬ Binary.RightUnital (min : ℚ → ℚ → ℚ) := Lattices.meet_not_rightUnital

theorem weakly_inversible : ¬ Binary.WeaklyInversible (min : ℚ → ℚ → ℚ) :=
  Lattices.meet_not_weaklyInversible

theorem left_cancellative : ¬ Binary.LeftCancellative (min : ℚ → ℚ → ℚ) :=
  Lattices.meet_not_leftCancellative

theorem associative : Binary.Associative (min : ℚ → ℚ → ℚ) := Lattices.meet_associative

theorem commutative : Binary.Commutative (min : ℚ → ℚ → ℚ) := Lattices.meet_commutative

theorem left_absorbant : ¬ Binary.LeftAbsorbant (min : ℚ → ℚ → ℚ) :=
  Lattices.meet_not_leftAbsorbant

theorem idempotent : Binary.Idempotent (min : ℚ → ℚ → ℚ) := Lattices.meet_idempotent

theorem unipotent : ¬ Binary.Unipotent (min : ℚ → ℚ → ℚ) := Lattices.meet_not_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent (min : ℚ → ℚ → ℚ) :=
  Lattices.meet_not_leftZeropotent

theorem well_defined : Binary.WellDefined (min : ℚ → ℚ → ℚ) := Lattices.meet_wellDefined

theorem left_unar : ¬ Binary.LeftUnar (min : ℚ → ℚ → ℚ) := Lattices.meet_not_leftUnar

end binary.rat.min
