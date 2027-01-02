import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Generic
import Proofs.pair.square_matrix.oplus_hadamard

/-! (ℝ^{2×2}, ⊕, ⊙) -/

namespace pair.matrix_2.oplus_hadamard
open Odbas

theorem left_distributive :
    Pair.LeftDistributive ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  pair.square_matrix.oplus_hadamard.left_distributive 2

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  pair.square_matrix.oplus_hadamard.right_distributive 2

theorem absorptive :
    ¬ Pair.Absorptive ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  pair.square_matrix.oplus_hadamard.absorptive 2

theorem annihilating :
    Pair.Annihilating ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  pair.square_matrix.oplus_hadamard.annihilating 2

theorem non_trivial :
    Pair.NonTrivial ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  pair.square_matrix.oplus_hadamard.non_trivial 2

theorem anticommutative :
    ¬ Pair.Anticommutative ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  pair.square_matrix.oplus_hadamard.anticommutative 2

theorem complemented :
    ¬ Pair.Complemented ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  pair.square_matrix.oplus_hadamard.complemented 2

theorem non_zero_inversible :
    ¬ Pair.NonZeroInversible ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  Generic.not_nonZeroInversible (R := Fin 2 → Fin 2 → ℝ) (x := fun _ => ![1, 0]) (y := fun _ => ![0, 1])
    (fun h => absurd (congrFun (congrFun h 0) 0) (by simp)) (fun h => absurd (congrFun (congrFun h 0) 1) (by simp))
    (by ext _ i; fin_cases i <;> simp)

theorem no_zero_divisors :
    ¬ Pair.NoZeroDivisors ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  Generic.not_noZeroDivisors (R := Fin 2 → Fin 2 → ℝ) (x := fun _ => ![1, 0]) (y := fun _ => ![0, 1])
    (fun h => absurd (congrFun (congrFun h 0) 0) (by simp)) (fun h => absurd (congrFun (congrFun h 0) 1) (by simp))
    (by ext _ i; fin_cases i <;> simp)

theorem modular :
    ¬ Pair.Modular ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  pair.square_matrix.oplus_hadamard.modular 2

end pair.matrix_2.oplus_hadamard
