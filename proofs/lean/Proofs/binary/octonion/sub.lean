import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (𝕆, −) as ℝ⁸, which is all that addition needs -/

namespace binary.octonion.sub
open Odbas

theorem closed : Binary.Closed ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_closed

theorem left_unital : ¬ Binary.LeftUnital ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_not_leftUnital (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem right_unital : Binary.RightUnital ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_rightUnital

theorem weakly_inversible : Binary.WeaklyInversible ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_weaklyInversible

theorem associative : ¬ Binary.Associative ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_not_associative (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem flexible : ¬ Binary.Flexible ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_not_flexible (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem commutative : ¬ Binary.Commutative ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_not_commutative (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_not_leftAbsorbant (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem right_absorbant :
    ¬ Binary.RightAbsorbant ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_not_rightAbsorbant (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem idempotent : ¬ Binary.Idempotent ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_not_idempotent (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem unipotent : Binary.Unipotent ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_unipotent

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_not_leftZeropotent (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_not_rightZeropotent (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem well_defined : Binary.WellDefined ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_not_leftUnar (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem right_unar : ¬ Binary.RightUnar ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_not_rightUnar (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_not_leftAutodistributive (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_not_rightAutodistributive (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem left_alternative :
    ¬ Binary.LeftAlternative ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_not_leftAlternative (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem right_alternative :
    ¬ Binary.RightAlternative ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_not_rightAlternative (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem medial : Binary.Medial ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_medial

theorem jordan_identity :
    Binary.JordanIdentity ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_jordanIdentity

theorem left_divisible :
    Binary.LeftDivisible ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_leftDivisible

theorem right_divisible :
    Binary.RightDivisible ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  Generic.sub_rightDivisible

theorem left_zero : ¬ Binary.LeftZero ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  fun h => absurd (h 1 0) (by norm_num)

theorem conservative : ¬ Binary.Conservative ((· - ·) : (Fin 8 → ℝ) → (Fin 8 → ℝ) → (Fin 8 → ℝ)) :=
  fun h => absurd (h 1 1) (by norm_num)

end binary.octonion.sub
