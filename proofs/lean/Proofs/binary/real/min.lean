import Mathlib.Basic.Real.Basic
import Odbas.Lattices
import Odbas.Generic

/-! (ℝ, min) -/

namespace binary.real.min
open Odbas

theorem closed : Binary.Closed (min : ℝ → ℝ → ℝ) := Lattices.meet_closed

theorem right_unital : ¬ Binary.RightUnital (min : ℝ → ℝ → ℝ) := Lattices.meet_not_rightUnital

theorem weakly_inversible : ¬ Binary.WeaklyInversible (min : ℝ → ℝ → ℝ) :=
  Lattices.meet_not_weaklyInversible

theorem left_cancellative : ¬ Binary.LeftCancellative (min : ℝ → ℝ → ℝ) :=
  Lattices.meet_not_leftCancellative

theorem associative : Binary.Associative (min : ℝ → ℝ → ℝ) := Lattices.meet_associative

theorem commutative : Binary.Commutative (min : ℝ → ℝ → ℝ) := Lattices.meet_commutative

theorem left_absorbant : ¬ Binary.LeftAbsorbant (min : ℝ → ℝ → ℝ) :=
  Lattices.meet_not_leftAbsorbant

theorem idempotent : Binary.Idempotent (min : ℝ → ℝ → ℝ) := Lattices.meet_idempotent

theorem unipotent : ¬ Binary.Unipotent (min : ℝ → ℝ → ℝ) := Lattices.meet_not_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent (min : ℝ → ℝ → ℝ) :=
  Lattices.meet_not_leftZeropotent

theorem well_defined : Binary.WellDefined (min : ℝ → ℝ → ℝ) := Lattices.meet_wellDefined

theorem left_unar : ¬ Binary.LeftUnar (min : ℝ → ℝ → ℝ) := Lattices.meet_not_leftUnar

theorem left_zero : ¬ Binary.LeftZero (min : ℝ → ℝ → ℝ) := fun h => absurd (h 1 0) (by norm_num)

theorem right_zero : ¬ Binary.RightZero (min : ℝ → ℝ → ℝ) := fun h => absurd (h 0 1) (by norm_num)

theorem conservative : Binary.Conservative (min : ℝ → ℝ → ℝ) := Lattices.meet_conservative

theorem central : ¬ Binary.Central (min : ℝ → ℝ → ℝ) := fun h => absurd (h 0 1 0) (by norm_num)

end binary.real.min
