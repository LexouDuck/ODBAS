import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic
import Odbas.Radicable
import Odbas.Torsion

/-! (ℝⁿ, ⊕) -/

namespace binary.vector.oplus
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.add_closed (G := Fin n → ℝ)

theorem unital : Binary.Unital ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.add_unital (G := Fin n → ℝ)

theorem inversible : Binary.Inversible ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.add_inversible (G := Fin n → ℝ)

theorem left_cancellative :
    Binary.LeftCancellative ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.add_left_cancellative (G := Fin n → ℝ)

theorem associative : Binary.Associative ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.add_associative (G := Fin n → ℝ)

theorem commutative : Binary.Commutative ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.add_commutative (G := Fin n → ℝ)

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.add_not_leftAbsorbant (G := Fin n → ℝ) (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.add_not_idempotent (G := Fin n → ℝ) (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem unipotent : ¬ Binary.Unipotent ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.add_not_unipotent (G := Fin n → ℝ) (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.add_not_leftZeropotent (G := Fin n → ℝ) (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem well_defined : Binary.WellDefined ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.add_wellDefined (G := Fin n → ℝ)

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.add_not_leftUnar (G := Fin n → ℝ) (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.add_not_leftAutodistributive (G := Fin n → ℝ) (x := fun _ => 1) fun h => absurd (congrFun h 0) (by norm_num)

theorem periodic : ¬ Binary.Periodic ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.add_not_periodic (G := Fin n → ℝ) (x := fun _ => 1) fun n h =>
  absurd (congrFun h 0) (by simpa using Nat.cast_add_one_ne_zero n)

theorem torsion_free :
    ∀ (n : ℕ) [NeZero n], Binary.TorsionFree ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  fun n _ => Torsion.module (G := Fin n → ℝ)

theorem radicable :
    ∀ (n : ℕ) [NeZero n], Binary.Radicable ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  fun n _ => Radicable.module

end binary.vector.oplus
