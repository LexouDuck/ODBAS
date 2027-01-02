import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Lattices
import Odbas.Symmetries

/-! (ℝ, max) -/

namespace binary.real.max
open Odbas

theorem closed : Binary.Closed (max : ℝ → ℝ → ℝ) := Lattices.join_closed

theorem right_unital : ¬ Binary.RightUnital (max : ℝ → ℝ → ℝ) := Lattices.join_not_rightUnital

theorem weakly_inversible : ¬ Binary.WeaklyInversible (max : ℝ → ℝ → ℝ) :=
  Lattices.join_not_weaklyInversible

theorem left_cancellative : ¬ Binary.LeftCancellative (max : ℝ → ℝ → ℝ) :=
  Lattices.join_not_leftCancellative

theorem associative : Binary.Associative (max : ℝ → ℝ → ℝ) := Lattices.join_associative

theorem commutative : Binary.Commutative (max : ℝ → ℝ → ℝ) := Lattices.join_commutative

theorem left_absorbant : ¬ Binary.LeftAbsorbant (max : ℝ → ℝ → ℝ) :=
  Lattices.join_not_leftAbsorbant

theorem idempotent : Binary.Idempotent (max : ℝ → ℝ → ℝ) := Lattices.join_idempotent

theorem unipotent : ¬ Binary.Unipotent (max : ℝ → ℝ → ℝ) := Lattices.join_not_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent (max : ℝ → ℝ → ℝ) :=
  Lattices.join_not_leftZeropotent

theorem well_defined : Binary.WellDefined (max : ℝ → ℝ → ℝ) := Lattices.join_wellDefined

theorem left_unar : ¬ Binary.LeftUnar (max : ℝ → ℝ → ℝ) := Lattices.join_not_leftUnar

theorem left_zero : ¬ Binary.LeftZero (max : ℝ → ℝ → ℝ) := fun h => absurd (h 0 1) (by norm_num)

theorem right_zero : ¬ Binary.RightZero (max : ℝ → ℝ → ℝ) := fun h => absurd (h 1 0) (by norm_num)

theorem conservative : Binary.Conservative (max : ℝ → ℝ → ℝ) := Lattices.join_conservative

theorem central : ¬ Binary.Central (max : ℝ → ℝ → ℝ) := fun h => absurd (h 0 0 1) (by norm_num)

theorem rigid : ¬ Binary.Rigid (max : ℝ → ℝ → ℝ) :=
  Symmetries.not_rigid_pair (· + 1) (· - 1) (fun a => add_sub_cancel_right a 1) (fun a => sub_add_cancel a 1) (fun a b => (max_add_add_right a b 1).symm) (a := 0) (by norm_num)

end binary.real.max
