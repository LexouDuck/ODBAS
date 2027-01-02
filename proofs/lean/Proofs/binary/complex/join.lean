import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Lattices
import Odbas.Symmetries

/-! (ℂ, ∨), on ℂ seen as ℝ²: a + bi is (a, b) -/

namespace binary.complex.join
open Odbas

theorem closed : Binary.Closed ((· ⊔ ·) : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) := Lattices.join_closed

theorem right_unital : ¬ Binary.RightUnital ((· ⊔ ·) : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) :=
  Lattices.join_not_rightUnital

theorem weakly_inversible : ¬ Binary.WeaklyInversible ((· ⊔ ·) : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) :=
  Lattices.join_not_weaklyInversible

theorem left_cancellative : ¬ Binary.LeftCancellative ((· ⊔ ·) : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) :=
  Lattices.join_not_leftCancellative

theorem associative : Binary.Associative ((· ⊔ ·) : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) :=
  Lattices.join_associative

theorem commutative : Binary.Commutative ((· ⊔ ·) : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) :=
  Lattices.join_commutative

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· ⊔ ·) : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) :=
  Lattices.join_not_leftAbsorbant

theorem idempotent : Binary.Idempotent ((· ⊔ ·) : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) :=
  Lattices.join_idempotent

theorem unipotent : ¬ Binary.Unipotent ((· ⊔ ·) : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) :=
  Lattices.join_not_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· ⊔ ·) : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) :=
  Lattices.join_not_leftZeropotent

theorem well_defined : Binary.WellDefined ((· ⊔ ·) : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) :=
  Lattices.join_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· ⊔ ·) : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) :=
  Lattices.join_not_leftUnar

theorem conservative : ¬ Binary.Conservative ((· ⊔ ·) : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) :=
  fun h => by simpa [Prod.ext_iff] using h (0, 1) (1, 0)

theorem rigid : ¬ Binary.Rigid ((· ⊔ ·) : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) :=
  Symmetries.not_rigid Prod.swap (fun _ => rfl) (fun _ _ => rfl) (a := (0, 1)) (by simp)

end binary.complex.join
