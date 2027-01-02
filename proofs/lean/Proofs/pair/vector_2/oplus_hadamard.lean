import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Generic
import Proofs.pair.vector.oplus_hadamard

/-! (ℝ², ⊕, ⊙) -/

namespace pair.vector_2.oplus_hadamard
open Odbas

theorem left_distributive :
    Pair.LeftDistributive ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.left_distributive 2

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.right_distributive 2

theorem absorptive : ¬ Pair.Absorptive ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.absorptive 2

theorem annihilating : Pair.Annihilating ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.annihilating 2

theorem non_trivial : Pair.NonTrivial ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.non_trivial 2

theorem anticommutative :
    ¬ Pair.Anticommutative ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.anticommutative 2

theorem complemented :
    ¬ Pair.Complemented ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.complemented 2

theorem non_zero_inversible :
    ¬ Pair.NonZeroInversible ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (· * ·) :=
  Generic.not_nonZeroInversible (R := Fin 2 → ℝ) (x := ![1, 0]) (y := ![0, 1])
    (fun h => absurd (congrFun h 0) (by simp)) (fun h => absurd (congrFun h 1) (by simp))
    (by ext i; fin_cases i <;> simp)

theorem no_zero_divisors :
    ¬ Pair.NoZeroDivisors ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (· * ·) :=
  Generic.not_noZeroDivisors (R := Fin 2 → ℝ) (x := ![1, 0]) (y := ![0, 1])
    (fun h => absurd (congrFun h 0) (by simp)) (fun h => absurd (congrFun h 1) (by simp))
    (by ext i; fin_cases i <;> simp)

theorem modular : ¬ Pair.Modular ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.modular 2

end pair.vector_2.oplus_hadamard
