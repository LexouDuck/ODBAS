import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Generic
import Proofs.pair.square_matrix.oplus_hadamard

/-! (ℝ^{3×3}, ⊕, ⊙) -/

namespace pair.matrix_3.oplus_hadamard
open Odbas

theorem left_distributive :
    Pair.LeftDistributive ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  pair.square_matrix.oplus_hadamard.left_distributive 3

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  pair.square_matrix.oplus_hadamard.right_distributive 3

theorem absorptive :
    ¬ Pair.Absorptive ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  pair.square_matrix.oplus_hadamard.absorptive 3

theorem annihilating :
    Pair.Annihilating ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  pair.square_matrix.oplus_hadamard.annihilating 3

theorem non_trivial :
    Pair.NonTrivial ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  pair.square_matrix.oplus_hadamard.non_trivial 3

theorem anticommutative :
    ¬ Pair.Anticommutative ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  pair.square_matrix.oplus_hadamard.anticommutative 3

theorem complemented :
    ¬ Pair.Complemented ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  pair.square_matrix.oplus_hadamard.complemented 3

theorem non_zero_inversible :
    ¬ Pair.NonZeroInversible ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  Generic.not_nonZeroInversible (R := Fin 3 → Fin 3 → ℝ) (x := fun _ => ![1, 0, 0]) (y := fun _ => ![0, 1, 0])
    (fun h => absurd (congrFun (congrFun h 0) 0) (by simp)) (fun h => absurd (congrFun (congrFun h 0) 1) (by simp))
    (by ext _ i; fin_cases i <;> simp)

theorem no_zero_divisors :
    ¬ Pair.NoZeroDivisors ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  Generic.not_noZeroDivisors (R := Fin 3 → Fin 3 → ℝ) (x := fun _ => ![1, 0, 0]) (y := fun _ => ![0, 1, 0])
    (fun h => absurd (congrFun (congrFun h 0) 0) (by simp)) (fun h => absurd (congrFun (congrFun h 0) 1) (by simp))
    (by ext _ i; fin_cases i <;> simp)

theorem modular :
    ¬ Pair.Modular ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  pair.square_matrix.oplus_hadamard.modular 3

end pair.matrix_3.oplus_hadamard
