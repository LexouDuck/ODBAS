import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Generic
import Proofs.pair.square_matrix.oplus_otimes

/-! (ℝ^{2×2}, ⊕, ⊗) -/

namespace pair.matrix_2.oplus_otimes
open Odbas

theorem left_distributive :
    Pair.LeftDistributive ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (· * ·) :=
  pair.square_matrix.oplus_otimes.left_distributive 2

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (· * ·) :=
  pair.square_matrix.oplus_otimes.right_distributive 2

theorem absorptive :
    ¬ Pair.Absorptive ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (· * ·) :=
  pair.square_matrix.oplus_otimes.absorptive 2

theorem annihilating :
    Pair.Annihilating ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (· * ·) :=
  pair.square_matrix.oplus_otimes.annihilating 2

theorem non_trivial :
    Pair.NonTrivial ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (· * ·) :=
  pair.square_matrix.oplus_otimes.non_trivial 2

theorem anticommutative :
    ¬ Pair.Anticommutative ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (· * ·) :=
  pair.square_matrix.oplus_otimes.anticommutative 2

theorem complemented :
    ¬ Pair.Complemented ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (· * ·) :=
  pair.square_matrix.oplus_otimes.complemented 2

theorem non_zero_inversible :
    ¬ Pair.NonZeroInversible ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (· * ·) :=
  Generic.not_nonZeroInversible (R := Matrix (Fin 2) (Fin 2) ℝ) (x := !![1, 0; 0, 0]) (y := !![0, 0; 0, 1])
    (fun h => absurd (congrFun (congrFun h 0) 0) (by simp)) (fun h => absurd (congrFun (congrFun h 1) 1) (by simp))
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ])

theorem no_zero_divisors :
    ¬ Pair.NoZeroDivisors ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (· * ·) :=
  Generic.not_noZeroDivisors (R := Matrix (Fin 2) (Fin 2) ℝ) (x := !![1, 0; 0, 0]) (y := !![0, 0; 0, 1])
    (fun h => absurd (congrFun (congrFun h 0) 0) (by simp)) (fun h => absurd (congrFun (congrFun h 1) 1) (by simp))
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ])

theorem modular :
    ¬ Pair.Modular ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (· * ·) :=
  pair.square_matrix.oplus_otimes.modular 2

end pair.matrix_2.oplus_otimes
