import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Odbas.Generic
import Odbas.Matrices

/-! (ℝ^{n×n}, ⊕, ⊗) -/

namespace pair.square_matrix.oplus_otimes
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

theorem left_distributive :
    Pair.LeftDistributive ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (· * ·) :=
  Generic.distributive_left

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (· * ·) :=
  Generic.distributive_right

theorem absorptive :
    ¬ Pair.Absorptive ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (· * ·) :=
  Generic.not_absorptive

theorem annihilating :
    Pair.Annihilating ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (· * ·) :=
  Generic.annihilating

theorem non_trivial :
    Pair.NonTrivial ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (· * ·) :=
  Generic.nonTrivial

theorem anticommutative :
    ¬ Pair.Anticommutative ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (· * ·) :=
  Generic.not_anticommutative fun h =>
  absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem complemented :
    ¬ Pair.Complemented ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (· * ·) :=
  Generic.not_complemented fun h =>
  absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem non_zero_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Pair.NonZeroInversible ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (· * ·) :=
  fun h => Generic.not_nonZeroInversible (R := Matrix (Fin 2) (Fin 2) ℝ)
    (x := !![1, 0; 0, 0]) (y := !![0, 0; 0, 1])
    (fun h => absurd (congrFun (congrFun h 0) 0) (by simp)) (fun h => absurd (congrFun (congrFun h 1) 1) (by simp))
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) (h 2)

theorem no_zero_divisors :
    ¬ ∀ (n : ℕ) [NeZero n], Pair.NoZeroDivisors ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (· * ·) :=
  fun h => Generic.not_noZeroDivisors (R := Matrix (Fin 2) (Fin 2) ℝ)
    (x := !![1, 0; 0, 0]) (y := !![0, 0; 0, 1])
    (fun h => absurd (congrFun (congrFun h 0) 0) (by simp)) (fun h => absurd (congrFun (congrFun h 1) 1) (by simp))
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) (h 2)

theorem modular :
    ¬ Pair.Modular ((· + ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (· * ·) :=
  Generic.mul_not_modular (x := Matrix.diagonal fun _ => 2)
    fun h => absurd (congrFun (congrFun h 0) 0) (by simp)

end pair.square_matrix.oplus_otimes
