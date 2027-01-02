import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Generic
import Proofs.pair.vector.oplus_hadamard

/-! (ℝ⁴, ⊕, ⊙) -/

namespace pair.vector_4.oplus_hadamard
open Odbas

theorem left_distributive :
    Pair.LeftDistributive ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.left_distributive 4

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.right_distributive 4

theorem absorptive : ¬ Pair.Absorptive ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.absorptive 4

theorem annihilating : Pair.Annihilating ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.annihilating 4

theorem non_trivial : Pair.NonTrivial ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.non_trivial 4

theorem anticommutative :
    ¬ Pair.Anticommutative ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.anticommutative 4

theorem complemented :
    ¬ Pair.Complemented ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.complemented 4

theorem non_zero_inversible :
    ¬ Pair.NonZeroInversible ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) (· * ·) :=
  Generic.not_nonZeroInversible (R := Fin 4 → ℝ) (x := ![1, 0, 0, 0]) (y := ![0, 1, 0, 0])
    (fun h => absurd (congrFun h 0) (by simp)) (fun h => absurd (congrFun h 1) (by simp))
    (by ext i; fin_cases i <;> simp)

theorem no_zero_divisors :
    ¬ Pair.NoZeroDivisors ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) (· * ·) :=
  Generic.not_noZeroDivisors (R := Fin 4 → ℝ) (x := ![1, 0, 0, 0]) (y := ![0, 1, 0, 0])
    (fun h => absurd (congrFun h 0) (by simp)) (fun h => absurd (congrFun h 1) (by simp))
    (by ext i; fin_cases i <;> simp)

theorem modular : ¬ Pair.Modular ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.modular 4

end pair.vector_4.oplus_hadamard
