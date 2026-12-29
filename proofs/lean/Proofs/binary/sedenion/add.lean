import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (𝕊, +) as ℝ¹⁶, which is all that addition needs -/

namespace binary.sedenion.add
open Odbas

theorem closed : Binary.Closed ((· + ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.add_closed

theorem unital : Binary.Unital ((· + ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.add_unital

theorem inversible : Binary.Inversible ((· + ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.add_inversible

theorem left_cancellative :
    Binary.LeftCancellative ((· + ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.add_left_cancellative

theorem associative : Binary.Associative ((· + ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.add_associative

theorem commutative : Binary.Commutative ((· + ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.add_commutative

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· + ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.add_not_leftAbsorbant (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.add_not_idempotent (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem unipotent : ¬ Binary.Unipotent ((· + ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.add_not_unipotent (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· + ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.add_not_leftZeropotent (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem well_defined :
    Binary.WellDefined ((· + ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.add_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.add_not_leftUnar (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.add_not_leftAutodistributive (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem left_zero : ¬ Binary.LeftZero ((· + ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· + ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  fun h => absurd (h 1) (by norm_num)

theorem periodic : ¬ Binary.Periodic ((· + ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.add_not_periodic (x := fun _ => 1) fun n h =>
  absurd (congrFun h 0) (by simpa using Nat.cast_add_one_ne_zero n)

end binary.sedenion.add
