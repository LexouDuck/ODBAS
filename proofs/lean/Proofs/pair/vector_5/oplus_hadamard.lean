import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Generic
import Proofs.pair.vector.oplus_hadamard

/-! (ℝ⁵, ⊕, ⊙) -/

namespace pair.vector_5.oplus_hadamard
open Odbas

theorem left_distributive :
    Pair.LeftDistributive ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.left_distributive 5

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.right_distributive 5

theorem absorptive : ¬ Pair.Absorptive ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.absorptive 5

theorem annihilating : Pair.Annihilating ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.annihilating 5

theorem non_trivial : Pair.NonTrivial ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.non_trivial 5

theorem anticommutative :
    ¬ Pair.Anticommutative ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.anticommutative 5

theorem complemented :
    ¬ Pair.Complemented ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.complemented 5

theorem non_zero_inversible :
    ¬ Pair.NonZeroInversible ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) (· * ·) :=
  Generic.not_nonZeroInversible (R := Fin 5 → ℝ) (x := ![1, 0, 0, 0, 0]) (y := ![0, 1, 0, 0, 0])
    (fun h => absurd (congrFun h 0) (by simp)) (fun h => absurd (congrFun h 1) (by simp))
    (by ext i; fin_cases i <;> simp)

theorem no_zero_divisors :
    ¬ Pair.NoZeroDivisors ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) (· * ·) :=
  Generic.not_noZeroDivisors (R := Fin 5 → ℝ) (x := ![1, 0, 0, 0, 0]) (y := ![0, 1, 0, 0, 0])
    (fun h => absurd (congrFun h 0) (by simp)) (fun h => absurd (congrFun h 1) (by simp))
    (by ext i; fin_cases i <;> simp)

theorem modular : ¬ Pair.Modular ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) (· * ·) :=
  pair.vector.oplus_hadamard.modular 5

end pair.vector_5.oplus_hadamard
