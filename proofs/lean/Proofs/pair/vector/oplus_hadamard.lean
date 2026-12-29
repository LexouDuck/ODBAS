import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (ℝⁿ, ⊕, ⊙) -/

namespace pair.vector.oplus_hadamard
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

theorem left_distributive :
    Pair.LeftDistributive ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (· * ·) :=
  Generic.distributive_left (R := Fin n → ℝ)

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (· * ·) :=
  Generic.distributive_right (R := Fin n → ℝ)

theorem absorptive :
    ¬ Pair.Absorptive ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (· * ·) :=
  Generic.not_absorptive (R := Fin n → ℝ)

theorem annihilating :
    Pair.Annihilating ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (· * ·) :=
  Generic.annihilating (R := Fin n → ℝ)

theorem non_trivial :
    Pair.NonTrivial ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (· * ·) :=
  Generic.nonTrivial (R := Fin n → ℝ)

theorem anticommutative :
    ¬ Pair.Anticommutative ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (· * ·) :=
  Generic.not_anticommutative (R := Fin n → ℝ) fun h =>
  absurd (congrFun h 0) (by norm_num)

theorem complemented :
    ¬ Pair.Complemented ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (· * ·) :=
  Generic.not_complemented (R := Fin n → ℝ) fun h =>
  absurd (congrFun h 0) (by norm_num)

theorem non_zero_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Pair.NonZeroInversible ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (· * ·) :=
  fun h => Generic.not_nonZeroInversible (R := Fin 2 → ℝ)
    (x := ![1, 0]) (y := ![0, 1])
    (fun h => absurd (congrFun h 0) (by simp)) (fun h => absurd (congrFun h 1) (by simp))
    (by ext i; fin_cases i <;> simp) (h 2)

theorem no_zero_divisors :
    ¬ ∀ (n : ℕ) [NeZero n], Pair.NoZeroDivisors ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (· * ·) :=
  fun h => Generic.not_noZeroDivisors (R := Fin 2 → ℝ)
    (x := ![1, 0]) (y := ![0, 1])
    (fun h => absurd (congrFun h 0) (by simp)) (fun h => absurd (congrFun h 1) (by simp))
    (by ext i; fin_cases i <;> simp) (h 2)

theorem modular : ¬ Pair.Modular ((· + ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (· * ·) :=
  Generic.mul_not_modular (R := Fin n → ℝ) (x := fun _ => 2) fun h => absurd (congrFun h 0) (by norm_num)

end pair.vector.oplus_hadamard
