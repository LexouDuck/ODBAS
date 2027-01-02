import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Generic
import Proofs.pair.vector.oplus_hadamard

/-! (ℝ³, ⊕, ⊙) -/

namespace pair.vector_3.oplus_hadamard
open Odbas

theorem left_distributive :
    Pair.LeftDistributive ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.left_distributive 3

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.right_distributive 3

theorem absorptive : ¬ Pair.Absorptive ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.absorptive 3

theorem annihilating : Pair.Annihilating ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.annihilating 3

theorem non_trivial : Pair.NonTrivial ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.non_trivial 3

theorem anticommutative :
    ¬ Pair.Anticommutative ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.anticommutative 3

theorem complemented :
    ¬ Pair.Complemented ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.complemented 3

theorem non_zero_inversible :
    ¬ Pair.NonZeroInversible ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (· * ·) :=
  Generic.not_nonZeroInversible (R := Fin 3 → ℝ) (x := ![1, 0, 0]) (y := ![0, 1, 0])
    (fun h => absurd (congrFun h 0) (by simp)) (fun h => absurd (congrFun h 1) (by simp))
    (by ext i; fin_cases i <;> simp)

theorem no_zero_divisors :
    ¬ Pair.NoZeroDivisors ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (· * ·) :=
  Generic.not_noZeroDivisors (R := Fin 3 → ℝ) (x := ![1, 0, 0]) (y := ![0, 1, 0])
    (fun h => absurd (congrFun h 0) (by simp)) (fun h => absurd (congrFun h 1) (by simp))
    (by ext i; fin_cases i <;> simp)

theorem modular : ¬ Pair.Modular ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.modular 3

end pair.vector_3.oplus_hadamard
