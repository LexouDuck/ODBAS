import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum
import Odbas.Generic
import Odbas.Matrices
import Odbas.Radicable
import Odbas.Torsion

/-! (ℝ^{m×n}, ⊕) -/

namespace binary.matrix.oplus
open Odbas
variable (m n : ℕ) [NeZero m] [NeZero n]
set_option linter.unusedSectionVars false

theorem closed :
    Binary.Closed ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.add_closed (G := Fin m → Fin n → ℝ)

theorem unital :
    Binary.Unital ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.add_unital (G := Fin m → Fin n → ℝ)

theorem inversible :
    Binary.Inversible ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.add_inversible (G := Fin m → Fin n → ℝ)

theorem left_cancellative :
    Binary.LeftCancellative ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.add_left_cancellative (G := Fin m → Fin n → ℝ)

theorem associative :
    Binary.Associative ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.add_associative (G := Fin m → Fin n → ℝ)

theorem commutative :
    Binary.Commutative ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.add_commutative (G := Fin m → Fin n → ℝ)

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.add_not_leftAbsorbant (G := Fin m → Fin n → ℝ) (x := fun _ _ => 1) fun h => absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem idempotent :
    ¬ Binary.Idempotent ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.add_not_idempotent (G := Fin m → Fin n → ℝ) (x := fun _ _ => 1) fun h => absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem unipotent :
    ¬ Binary.Unipotent ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.add_not_unipotent (G := Fin m → Fin n → ℝ) (x := fun _ _ => 1) fun h => absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.add_not_leftZeropotent (G := Fin m → Fin n → ℝ) (x := fun _ _ => 1) fun h => absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem well_defined :
    Binary.WellDefined ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.add_wellDefined (G := Fin m → Fin n → ℝ)

theorem left_unar :
    ¬ Binary.LeftUnar ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.add_not_leftUnar (G := Fin m → Fin n → ℝ) (x := fun _ _ => 1) fun h => absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.add_not_leftAutodistributive (G := Fin m → Fin n → ℝ) (x := fun _ _ => 1) fun h => absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem periodic :
    ¬ Binary.Periodic ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.add_not_periodic (G := Fin m → Fin n → ℝ) (x := fun _ _ => 1) fun n h =>
  absurd (congrFun (congrFun h 0) 0) (by simpa using Nat.cast_add_one_ne_zero n)

theorem torsion_free :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], Binary.TorsionFree ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  fun m n _ _ => Torsion.module (G := Fin m → Fin n → ℝ)

theorem radicable :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], Binary.Radicable ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  fun m n _ _ => Radicable.module

end binary.matrix.oplus
