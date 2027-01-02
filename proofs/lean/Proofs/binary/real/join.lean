import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Lattices
import Odbas.Symmetries

/-! (ℝ, ∨) -/

namespace binary.real.join
open Odbas

theorem closed : Binary.Closed ((· ⊔ ·) : ℝ → ℝ → ℝ) := Lattices.join_closed

theorem right_unital : ¬ Binary.RightUnital ((· ⊔ ·) : ℝ → ℝ → ℝ) :=
  Lattices.join_not_rightUnital

theorem weakly_inversible : ¬ Binary.WeaklyInversible ((· ⊔ ·) : ℝ → ℝ → ℝ) :=
  Lattices.join_not_weaklyInversible

theorem left_cancellative : ¬ Binary.LeftCancellative ((· ⊔ ·) : ℝ → ℝ → ℝ) :=
  Lattices.join_not_leftCancellative

theorem associative : Binary.Associative ((· ⊔ ·) : ℝ → ℝ → ℝ) := Lattices.join_associative

theorem commutative : Binary.Commutative ((· ⊔ ·) : ℝ → ℝ → ℝ) := Lattices.join_commutative

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· ⊔ ·) : ℝ → ℝ → ℝ) :=
  Lattices.join_not_leftAbsorbant

theorem idempotent : Binary.Idempotent ((· ⊔ ·) : ℝ → ℝ → ℝ) := Lattices.join_idempotent

theorem unipotent : ¬ Binary.Unipotent ((· ⊔ ·) : ℝ → ℝ → ℝ) := Lattices.join_not_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· ⊔ ·) : ℝ → ℝ → ℝ) :=
  Lattices.join_not_leftZeropotent

theorem well_defined : Binary.WellDefined ((· ⊔ ·) : ℝ → ℝ → ℝ) := Lattices.join_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· ⊔ ·) : ℝ → ℝ → ℝ) := Lattices.join_not_leftUnar

theorem left_zero : ¬ Binary.LeftZero ((· ⊔ ·) : ℝ → ℝ → ℝ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· ⊔ ·) : ℝ → ℝ → ℝ) :=
  fun h => absurd (h 1 0) (by norm_num)

theorem conservative : Binary.Conservative ((· ⊔ ·) : ℝ → ℝ → ℝ) := Lattices.join_conservative

theorem central : ¬ Binary.Central ((· ⊔ ·) : ℝ → ℝ → ℝ) :=
  fun h => absurd (h 0 0 1) (by norm_num)

theorem rigid : ¬ Binary.Rigid ((· ⊔ ·) : ℝ → ℝ → ℝ) :=
  Symmetries.not_rigid_pair (· + 1) (· - 1) (fun a => add_sub_cancel_right a 1) (fun a => sub_add_cancel a 1) (fun a b => (max_add_add_right a b 1).symm) (a := 0) (by norm_num)

end binary.real.join
