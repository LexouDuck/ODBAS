import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic
import Odbas.Radicable
import Odbas.Torsion

/-! (ℝ^{m×n×o}, ⊕) -/

namespace binary.tensor_3.oplus
open Odbas
variable (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o]
set_option linter.unusedSectionVars false

theorem closed :
    Binary.Closed ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.add_closed (G := Fin m → Fin n → Fin o → ℝ)

theorem unital :
    Binary.Unital ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.add_unital (G := Fin m → Fin n → Fin o → ℝ)

theorem inversible :
    Binary.Inversible ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.add_inversible (G := Fin m → Fin n → Fin o → ℝ)

theorem left_cancellative :
    Binary.LeftCancellative ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.add_left_cancellative (G := Fin m → Fin n → Fin o → ℝ)

theorem associative :
    Binary.Associative ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.add_associative (G := Fin m → Fin n → Fin o → ℝ)

theorem commutative :
    Binary.Commutative ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.add_commutative (G := Fin m → Fin n → Fin o → ℝ)

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.add_not_leftAbsorbant (G := Fin m → Fin n → Fin o → ℝ) (x := fun _ _ _ => 1) fun h => absurd (congrFun (congrFun (congrFun h 0) 0) 0) (by norm_num)

theorem idempotent :
    ¬ Binary.Idempotent ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.add_not_idempotent (G := Fin m → Fin n → Fin o → ℝ) (x := fun _ _ _ => 1) fun h => absurd (congrFun (congrFun (congrFun h 0) 0) 0) (by norm_num)

theorem unipotent :
    ¬ Binary.Unipotent ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.add_not_unipotent (G := Fin m → Fin n → Fin o → ℝ) (x := fun _ _ _ => 1) fun h => absurd (congrFun (congrFun (congrFun h 0) 0) 0) (by norm_num)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.add_not_leftZeropotent (G := Fin m → Fin n → Fin o → ℝ) (x := fun _ _ _ => 1) fun h => absurd (congrFun (congrFun (congrFun h 0) 0) 0) (by norm_num)

theorem well_defined :
    Binary.WellDefined ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.add_wellDefined (G := Fin m → Fin n → Fin o → ℝ)

theorem left_unar :
    ¬ Binary.LeftUnar ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.add_not_leftUnar (G := Fin m → Fin n → Fin o → ℝ) (x := fun _ _ _ => 1) fun h => absurd (congrFun (congrFun (congrFun h 0) 0) 0) (by norm_num)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.add_not_leftAutodistributive (G := Fin m → Fin n → Fin o → ℝ) (x := fun _ _ _ => 1) fun h => absurd (congrFun (congrFun (congrFun h 0) 0) 0) (by norm_num)

theorem periodic :
    ¬ Binary.Periodic ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.add_not_periodic (G := Fin m → Fin n → Fin o → ℝ) (x := fun _ _ _ => 1) fun n h =>
  absurd (congrFun (congrFun (congrFun h 0) 0) 0) (by simpa using Nat.cast_add_one_ne_zero n)

theorem torsion_free :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Binary.TorsionFree ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  fun m n o _ _ _ => Torsion.module (G := Fin m → Fin n → Fin o → ℝ)

theorem radicable :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Binary.Radicable ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  fun m n o _ _ _ => Radicable.module

end binary.tensor_3.oplus
