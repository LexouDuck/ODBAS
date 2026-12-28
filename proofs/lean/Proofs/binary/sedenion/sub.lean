import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (𝕊, −) as ℝ¹⁶, which is all that addition needs -/

namespace binary.sedenion.sub
open Odbas

theorem closed : Binary.Closed ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_closed

theorem left_unital :
    ¬ Binary.LeftUnital ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_not_leftUnital (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem right_unital :
    Binary.RightUnital ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_rightUnital

theorem weakly_inversible : Binary.WeaklyInversible ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_weaklyInversible

theorem associative :
    ¬ Binary.Associative ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_not_associative (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem flexible : ¬ Binary.Flexible ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_not_flexible (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem commutative :
    ¬ Binary.Commutative ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_not_commutative (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_not_leftAbsorbant (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem right_absorbant :
    ¬ Binary.RightAbsorbant ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_not_rightAbsorbant (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem idempotent : ¬ Binary.Idempotent ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_not_idempotent (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem unipotent : Binary.Unipotent ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_unipotent

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_not_leftZeropotent (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_not_rightZeropotent (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem well_defined :
    Binary.WellDefined ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_not_leftUnar (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem right_unar : ¬ Binary.RightUnar ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_not_rightUnar (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_not_leftAutodistributive (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_not_rightAutodistributive (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem left_alternative :
    ¬ Binary.LeftAlternative ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_not_leftAlternative (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem right_alternative :
    ¬ Binary.RightAlternative ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_not_rightAlternative (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem medial : Binary.Medial ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_medial

theorem jordan_identity :
    Binary.JordanIdentity ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_jordanIdentity

theorem left_divisible :
    Binary.LeftDivisible ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_leftDivisible

theorem right_divisible :
    Binary.RightDivisible ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  Generic.sub_rightDivisible

theorem left_zero : ¬ Binary.LeftZero ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  fun h => absurd (h 1 0) (by norm_num)

theorem conservative :
    ¬ Binary.Conservative ((· - ·) : (Fin 16 → ℝ) → (Fin 16 → ℝ) → (Fin 16 → ℝ)) :=
  fun h => absurd (h 1 1) (by norm_num)

end binary.sedenion.sub
