import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Lattices
import Odbas.Symmetries

/-! (ℚ, max) -/

namespace binary.rat.max
open Odbas

theorem closed : Binary.Closed (max : ℚ → ℚ → ℚ) := Lattices.join_closed

theorem right_unital : ¬ Binary.RightUnital (max : ℚ → ℚ → ℚ) := Lattices.join_not_rightUnital

theorem weakly_inversible : ¬ Binary.WeaklyInversible (max : ℚ → ℚ → ℚ) :=
  Lattices.join_not_weaklyInversible

theorem left_cancellative : ¬ Binary.LeftCancellative (max : ℚ → ℚ → ℚ) :=
  Lattices.join_not_leftCancellative

theorem associative : Binary.Associative (max : ℚ → ℚ → ℚ) := Lattices.join_associative

theorem commutative : Binary.Commutative (max : ℚ → ℚ → ℚ) := Lattices.join_commutative

theorem left_absorbant : ¬ Binary.LeftAbsorbant (max : ℚ → ℚ → ℚ) :=
  Lattices.join_not_leftAbsorbant

theorem idempotent : Binary.Idempotent (max : ℚ → ℚ → ℚ) := Lattices.join_idempotent

theorem unipotent : ¬ Binary.Unipotent (max : ℚ → ℚ → ℚ) := Lattices.join_not_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent (max : ℚ → ℚ → ℚ) :=
  Lattices.join_not_leftZeropotent

theorem well_defined : Binary.WellDefined (max : ℚ → ℚ → ℚ) := Lattices.join_wellDefined

theorem left_unar : ¬ Binary.LeftUnar (max : ℚ → ℚ → ℚ) := Lattices.join_not_leftUnar

theorem left_zero : ¬ Binary.LeftZero (max : ℚ → ℚ → ℚ) := fun h => absurd (h 0 1) (by norm_num)

theorem right_zero : ¬ Binary.RightZero (max : ℚ → ℚ → ℚ) := fun h => absurd (h 1 0) (by norm_num)

theorem conservative : Binary.Conservative (max : ℚ → ℚ → ℚ) := Lattices.join_conservative

theorem central : ¬ Binary.Central (max : ℚ → ℚ → ℚ) := fun h => absurd (h 0 0 1) (by norm_num)

theorem rigid : ¬ Binary.Rigid (max : ℚ → ℚ → ℚ) :=
  Symmetries.not_rigid_pair (· + 1) (· - 1) (fun a => add_sub_cancel_right a 1) (fun a => sub_add_cancel a 1) (fun a b => (max_add_add_right a b 1).symm) (a := 0) (by norm_num)

end binary.rat.max
