import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Lattices
import Odbas.Symmetries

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

theorem left_zero : ¬ Binary.LeftZero (min : ℚ → ℚ → ℚ) := fun h => absurd (h 1 0) (by norm_num)

theorem right_zero : ¬ Binary.RightZero (min : ℚ → ℚ → ℚ) := fun h => absurd (h 0 1) (by norm_num)

theorem conservative : Binary.Conservative (min : ℚ → ℚ → ℚ) := Lattices.meet_conservative

theorem central : ¬ Binary.Central (min : ℚ → ℚ → ℚ) := fun h => absurd (h 0 1 0) (by norm_num)

theorem rigid : ¬ Binary.Rigid (min : ℚ → ℚ → ℚ) :=
  Symmetries.not_rigid_pair (· + 1) (· - 1) (fun a => add_sub_cancel_right a 1) (fun a => sub_add_cancel a 1) (fun a b => (min_add_add_right a b 1).symm) (a := 0) (by norm_num)

end binary.rat.min
