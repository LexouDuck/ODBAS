import Mathlib.Basic.Real.Basic
import Odbas.Lattices
import Odbas.Generic

/-! (ℝ, ∧) -/

namespace binary.real.meet
open Odbas

theorem closed : Binary.Closed ((· ⊓ ·) : ℝ → ℝ → ℝ) := Lattices.meet_closed

theorem right_unital : ¬ Binary.RightUnital ((· ⊓ ·) : ℝ → ℝ → ℝ) :=
  Lattices.meet_not_rightUnital

theorem weakly_inversible : ¬ Binary.WeaklyInversible ((· ⊓ ·) : ℝ → ℝ → ℝ) :=
  Lattices.meet_not_weaklyInversible

theorem left_cancellative : ¬ Binary.LeftCancellative ((· ⊓ ·) : ℝ → ℝ → ℝ) :=
  Lattices.meet_not_leftCancellative

theorem associative : Binary.Associative ((· ⊓ ·) : ℝ → ℝ → ℝ) := Lattices.meet_associative

theorem commutative : Binary.Commutative ((· ⊓ ·) : ℝ → ℝ → ℝ) := Lattices.meet_commutative

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· ⊓ ·) : ℝ → ℝ → ℝ) :=
  Lattices.meet_not_leftAbsorbant

theorem idempotent : Binary.Idempotent ((· ⊓ ·) : ℝ → ℝ → ℝ) := Lattices.meet_idempotent

theorem unipotent : ¬ Binary.Unipotent ((· ⊓ ·) : ℝ → ℝ → ℝ) := Lattices.meet_not_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· ⊓ ·) : ℝ → ℝ → ℝ) :=
  Lattices.meet_not_leftZeropotent

theorem well_defined : Binary.WellDefined ((· ⊓ ·) : ℝ → ℝ → ℝ) := Lattices.meet_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· ⊓ ·) : ℝ → ℝ → ℝ) := Lattices.meet_not_leftUnar

theorem left_zero : ¬ Binary.LeftZero ((· ⊓ ·) : ℝ → ℝ → ℝ) :=
  fun h => absurd (h 1 0) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· ⊓ ·) : ℝ → ℝ → ℝ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem conservative : Binary.Conservative ((· ⊓ ·) : ℝ → ℝ → ℝ) := Lattices.meet_conservative

theorem central : ¬ Binary.Central ((· ⊓ ·) : ℝ → ℝ → ℝ) :=
  fun h => absurd (h 0 1 0) (by norm_num)

end binary.real.meet
