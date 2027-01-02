import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic
import Odbas.Radicable
import Odbas.Torsion

/-! (ℝ^{i₁×…×iₙ}, ⊕) -/

namespace binary.tensor_n.oplus
open Odbas
variable (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)]
set_option linter.unusedSectionVars false

theorem closed :
    Binary.Closed ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.add_closed (G := (∀ k, Fin (i k)) → ℝ)

theorem unital :
    Binary.Unital ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.add_unital (G := (∀ k, Fin (i k)) → ℝ)

theorem inversible :
    Binary.Inversible ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.add_inversible (G := (∀ k, Fin (i k)) → ℝ)

theorem left_cancellative :
    Binary.LeftCancellative ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.add_left_cancellative (G := (∀ k, Fin (i k)) → ℝ)

theorem associative :
    Binary.Associative ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.add_associative (G := (∀ k, Fin (i k)) → ℝ)

theorem commutative :
    Binary.Commutative ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.add_commutative (G := (∀ k, Fin (i k)) → ℝ)

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.add_not_leftAbsorbant (G := (∀ k, Fin (i k)) → ℝ) (x := fun _ => 1) fun h => absurd (congrFun h fun _ => 0) (by norm_num)

theorem idempotent :
    ¬ Binary.Idempotent ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.add_not_idempotent (G := (∀ k, Fin (i k)) → ℝ) (x := fun _ => 1) fun h => absurd (congrFun h fun _ => 0) (by norm_num)

theorem unipotent :
    ¬ Binary.Unipotent ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.add_not_unipotent (G := (∀ k, Fin (i k)) → ℝ) (x := fun _ => 1) fun h => absurd (congrFun h fun _ => 0) (by norm_num)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.add_not_leftZeropotent (G := (∀ k, Fin (i k)) → ℝ) (x := fun _ => 1) fun h => absurd (congrFun h fun _ => 0) (by norm_num)

theorem well_defined :
    Binary.WellDefined ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.add_wellDefined (G := (∀ k, Fin (i k)) → ℝ)

theorem left_unar :
    ¬ Binary.LeftUnar ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.add_not_leftUnar (G := (∀ k, Fin (i k)) → ℝ) (x := fun _ => 1) fun h => absurd (congrFun h fun _ => 0) (by norm_num)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.add_not_leftAutodistributive (G := (∀ k, Fin (i k)) → ℝ) (x := fun _ => 1) fun h => absurd (congrFun h fun _ => 0) (by norm_num)

theorem periodic :
    ¬ Binary.Periodic ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.add_not_periodic (G := (∀ k, Fin (i k)) → ℝ) (x := fun _ => 1) fun n h =>
  absurd (congrFun h fun _ => 0) (by simpa using Nat.cast_add_one_ne_zero n)

theorem torsion_free :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Binary.TorsionFree ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  fun n i _ => Torsion.module (G := (∀ k, Fin (i k)) → ℝ)

theorem radicable :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Binary.Radicable ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  fun n i _ => Radicable.module

end binary.tensor_n.oplus
