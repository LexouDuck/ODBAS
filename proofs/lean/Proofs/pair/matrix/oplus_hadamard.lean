import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Odbas.Generic
import Odbas.Matrices

/-! (ℝ^{m×n}, ⊕, ⊙) -/

namespace pair.matrix.oplus_hadamard
open Odbas
variable (m n : ℕ) [NeZero m] [NeZero n]
set_option linter.unusedSectionVars false

theorem left_distributive :
    Pair.LeftDistributive ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.distributive_left (R := Fin m → Fin n → ℝ)

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.distributive_right (R := Fin m → Fin n → ℝ)

theorem absorptive :
    ¬ Pair.Absorptive ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.not_absorptive (R := Fin m → Fin n → ℝ)

theorem annihilating :
    Pair.Annihilating ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.annihilating (R := Fin m → Fin n → ℝ)

theorem non_trivial :
    Pair.NonTrivial ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.nonTrivial (R := Fin m → Fin n → ℝ)

theorem anticommutative :
    ¬ Pair.Anticommutative ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.not_anticommutative (R := Fin m → Fin n → ℝ) fun h =>
  absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem complemented :
    ¬ Pair.Complemented ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.not_complemented (R := Fin m → Fin n → ℝ) fun h =>
  absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem non_zero_inversible :
    ¬ ∀ (m n : ℕ) [NeZero m] [NeZero n], Pair.NonZeroInversible ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  fun h => Generic.not_nonZeroInversible (R := Fin 1 → Fin 2 → ℝ)
    (x := fun _ => ![1, 0]) (y := fun _ => ![0, 1])
    (fun h => absurd (congrFun (congrFun h 0) 0) (by simp)) (fun h => absurd (congrFun (congrFun h 0) 1) (by simp))
    (by ext _ i; fin_cases i <;> simp) (h 1 2)

theorem no_zero_divisors :
    ¬ ∀ (m n : ℕ) [NeZero m] [NeZero n], Pair.NoZeroDivisors ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  fun h => Generic.not_noZeroDivisors (R := Fin 1 → Fin 2 → ℝ)
    (x := fun _ => ![1, 0]) (y := fun _ => ![0, 1])
    (fun h => absurd (congrFun (congrFun h 0) 0) (by simp)) (fun h => absurd (congrFun (congrFun h 0) 1) (by simp))
    (by ext _ i; fin_cases i <;> simp) (h 1 2)

theorem modular :
    ¬ Pair.Modular ((· + ·) : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_not_modular (R := Fin m → Fin n → ℝ) (x := fun _ _ => 2) fun h => absurd (congrFun (congrFun h 0) 0) (by norm_num)

end pair.matrix.oplus_hadamard
