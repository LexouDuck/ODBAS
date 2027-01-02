import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Generic
import Proofs.pair.square_matrix.oplus_otimes

/-! (ℝ^{3×3}, ⊕, ⊗) -/

namespace pair.matrix_3.oplus_otimes
open Odbas

theorem left_distributive :
    Pair.LeftDistributive ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (· * ·) :=
  pair.square_matrix.oplus_otimes.left_distributive 3

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (· * ·) :=
  pair.square_matrix.oplus_otimes.right_distributive 3

theorem absorptive :
    ¬ Pair.Absorptive ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (· * ·) :=
  pair.square_matrix.oplus_otimes.absorptive 3

theorem annihilating :
    Pair.Annihilating ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (· * ·) :=
  pair.square_matrix.oplus_otimes.annihilating 3

theorem non_trivial :
    Pair.NonTrivial ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (· * ·) :=
  pair.square_matrix.oplus_otimes.non_trivial 3

theorem anticommutative :
    ¬ Pair.Anticommutative ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (· * ·) :=
  pair.square_matrix.oplus_otimes.anticommutative 3

theorem complemented :
    ¬ Pair.Complemented ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (· * ·) :=
  pair.square_matrix.oplus_otimes.complemented 3

theorem non_zero_inversible :
    ¬ Pair.NonZeroInversible ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (· * ·) :=
  Generic.not_nonZeroInversible (R := Matrix (Fin 3) (Fin 3) ℝ) (x := !![1, 0, 0; 0, 0, 0; 0, 0, 0]) (y := !![0, 0, 0; 0, 1, 0; 0, 0, 0])
    (fun h => absurd (congrFun (congrFun h 0) 0) (by simp)) (fun h => absurd (congrFun (congrFun h 1) 1) (by simp))
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ])

theorem no_zero_divisors :
    ¬ Pair.NoZeroDivisors ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (· * ·) :=
  Generic.not_noZeroDivisors (R := Matrix (Fin 3) (Fin 3) ℝ) (x := !![1, 0, 0; 0, 0, 0; 0, 0, 0]) (y := !![0, 0, 0; 0, 1, 0; 0, 0, 0])
    (fun h => absurd (congrFun (congrFun h 0) 0) (by simp)) (fun h => absurd (congrFun (congrFun h 1) 1) (by simp))
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ])

theorem modular :
    ¬ Pair.Modular ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (· * ·) :=
  pair.square_matrix.oplus_otimes.modular 3

end pair.matrix_3.oplus_otimes
