import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum
import Odbas.Generic
import Odbas.Matrices
import Odbas.Radicable
import Odbas.Torsion

/-! (ℝ^{n×n}, ⊕) -/

namespace binary.square_matrix.oplus
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

theorem closed :
    Binary.Closed ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.add_closed (G := Fin n → Fin n → ℝ)

theorem unital :
    Binary.Unital ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.add_unital (G := Fin n → Fin n → ℝ)

theorem inversible :
    Binary.Inversible ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.add_inversible (G := Fin n → Fin n → ℝ)

theorem left_cancellative :
    Binary.LeftCancellative ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.add_left_cancellative (G := Fin n → Fin n → ℝ)

theorem associative :
    Binary.Associative ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.add_associative (G := Fin n → Fin n → ℝ)

theorem commutative :
    Binary.Commutative ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.add_commutative (G := Fin n → Fin n → ℝ)

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.add_not_leftAbsorbant (G := Fin n → Fin n → ℝ) (x := fun _ _ => 1) fun h => absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem idempotent :
    ¬ Binary.Idempotent ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.add_not_idempotent (G := Fin n → Fin n → ℝ) (x := fun _ _ => 1) fun h => absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem unipotent :
    ¬ Binary.Unipotent ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.add_not_unipotent (G := Fin n → Fin n → ℝ) (x := fun _ _ => 1) fun h => absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.add_not_leftZeropotent (G := Fin n → Fin n → ℝ) (x := fun _ _ => 1) fun h => absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem well_defined :
    Binary.WellDefined ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.add_wellDefined (G := Fin n → Fin n → ℝ)

theorem left_unar :
    ¬ Binary.LeftUnar ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.add_not_leftUnar (G := Fin n → Fin n → ℝ) (x := fun _ _ => 1) fun h => absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.add_not_leftAutodistributive (G := Fin n → Fin n → ℝ) (x := fun _ _ => 1) fun h => absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem periodic :
    ¬ Binary.Periodic ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.add_not_periodic (G := Fin n → Fin n → ℝ) (x := fun _ _ => 1) fun n h =>
  absurd (congrFun (congrFun h 0) 0) (by simpa using Nat.cast_add_one_ne_zero n)

theorem torsion_free :
    ∀ (n : ℕ) [NeZero n], Binary.TorsionFree ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  fun n _ => Torsion.module (G := Fin n → Fin n → ℝ)

theorem radicable :
    ∀ (n : ℕ) [NeZero n], Binary.Radicable ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  fun n _ => Radicable.module

end binary.square_matrix.oplus
