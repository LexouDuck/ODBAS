import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic
import Odbas.Radicable
import Odbas.Torsion

/-! (ℍ, +), partly from the first drafts of these proofs -/

namespace binary.quaternion.add
open Odbas

theorem closed : Binary.Closed ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.add_closed

theorem unital : Binary.Unital ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.add_unital

theorem inversible : Binary.Inversible ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.add_inversible

theorem left_cancellative :
    Binary.LeftCancellative ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.add_left_cancellative

theorem associative : Binary.Associative ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.add_associative

theorem commutative : Binary.Commutative ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  by
  intro a b
  ext
  all_goals apply add_comm

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.add_not_leftAbsorbant one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.add_not_idempotent one_ne_zero

theorem unipotent : ¬ Binary.Unipotent ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.add_not_unipotent (x := 1) fun h => absurd (congrArg QuaternionAlgebra.re h) (by norm_num)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.add_not_leftZeropotent one_ne_zero

theorem well_defined :
    Binary.WellDefined ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.add_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.add_not_leftUnar one_ne_zero

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.add_not_leftAutodistributive one_ne_zero

theorem left_zero : ¬ Binary.LeftZero ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  fun h => absurd (h 1) (by norm_num)

theorem periodic : ¬ Binary.Periodic ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.add_not_periodic (x := 1) fun n h =>
  absurd (congrArg QuaternionAlgebra.re h) (by simpa using Nat.cast_add_one_ne_zero n)

theorem central : ¬ Binary.Central ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  fun h => absurd (h 0 0 1) (by norm_num)

theorem torsion_free : Binary.TorsionFree ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Torsion.module (G := Quaternion ℝ)

theorem radicable : Binary.Radicable ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Radicable.module

end binary.quaternion.add
