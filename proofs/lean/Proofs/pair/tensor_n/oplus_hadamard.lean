import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (ℝ^{i₁×…×iₙ}, ⊕, ⊙) -/

namespace pair.tensor_n.oplus_hadamard
open Odbas
variable (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)]
set_option linter.unusedSectionVars false

theorem left_distributive :
    Pair.LeftDistributive ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) (· * ·) :=
  Generic.distributive_left (R := (∀ k, Fin (i k)) → ℝ)

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) (· * ·) :=
  Generic.distributive_right (R := (∀ k, Fin (i k)) → ℝ)

theorem absorptive :
    ¬ Pair.Absorptive ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) (· * ·) :=
  Generic.not_absorptive (R := (∀ k, Fin (i k)) → ℝ)

theorem annihilating :
    Pair.Annihilating ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) (· * ·) :=
  Generic.annihilating (R := (∀ k, Fin (i k)) → ℝ)

theorem non_trivial :
    Pair.NonTrivial ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) (· * ·) :=
  Generic.nonTrivial (R := (∀ k, Fin (i k)) → ℝ)

theorem anticommutative :
    ¬ Pair.Anticommutative ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) (· * ·) :=
  Generic.not_anticommutative (R := (∀ k, Fin (i k)) → ℝ) fun h =>
  absurd (congrFun h fun _ => 0) (by norm_num)

theorem complemented :
    ¬ Pair.Complemented ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) (· * ·) :=
  Generic.not_complemented (R := (∀ k, Fin (i k)) → ℝ) fun h =>
  absurd (congrFun h fun _ => 0) (by norm_num)

theorem non_zero_inversible :
    ¬ ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Pair.NonZeroInversible ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) (· * ·) :=
  fun h => Generic.not_nonZeroInversible (R := (Fin 1 → Fin 2) → ℝ)
    (x := fun j => ![1, 0] (j 0)) (y := fun j => ![0, 1] (j 0))
    (fun h => absurd (congrFun h fun _ => 0) (by simp)) (fun h => absurd (congrFun h fun _ => 1) (by simp))
    (by
      ext j; show ![1, 0] (j 0) * ![0, 1] (j 0) = (0 : ℝ)
      generalize j 0 = i; fin_cases i <;> simp) (h 1 (fun _ => 2))

theorem no_zero_divisors :
    ¬ ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], Pair.NoZeroDivisors ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) (· * ·) :=
  fun h => Generic.not_noZeroDivisors (R := (Fin 1 → Fin 2) → ℝ)
    (x := fun j => ![1, 0] (j 0)) (y := fun j => ![0, 1] (j 0))
    (fun h => absurd (congrFun h fun _ => 0) (by simp)) (fun h => absurd (congrFun h fun _ => 1) (by simp))
    (by
      ext j; show ![1, 0] (j 0) * ![0, 1] (j 0) = (0 : ℝ)
      generalize j 0 = i; fin_cases i <;> simp) (h 1 (fun _ => 2))

theorem modular :
    ¬ Pair.Modular ((· + ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) (· * ·) :=
  Generic.mul_not_modular (R := (∀ k, Fin (i k)) → ℝ) (x := fun _ => 2) fun h => absurd (congrFun h fun _ => 0) (by norm_num)

end pair.tensor_n.oplus_hadamard
