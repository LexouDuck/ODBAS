import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (ℝ^{m×n×o}, ⊕, ⊙) -/

namespace pair.tensor_3.oplus_hadamard
open Odbas
variable (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o]
set_option linter.unusedSectionVars false

theorem left_distributive :
    Pair.LeftDistributive ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) (· * ·) :=
  Generic.distributive_left (R := Fin m → Fin n → Fin o → ℝ)

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) (· * ·) :=
  Generic.distributive_right (R := Fin m → Fin n → Fin o → ℝ)

theorem absorptive :
    ¬ Pair.Absorptive ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) (· * ·) :=
  Generic.not_absorptive (R := Fin m → Fin n → Fin o → ℝ)

theorem annihilating :
    Pair.Annihilating ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) (· * ·) :=
  Generic.annihilating (R := Fin m → Fin n → Fin o → ℝ)

theorem non_trivial :
    Pair.NonTrivial ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) (· * ·) :=
  Generic.nonTrivial (R := Fin m → Fin n → Fin o → ℝ)

theorem anticommutative :
    ¬ Pair.Anticommutative ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) (· * ·) :=
  Generic.not_anticommutative (R := Fin m → Fin n → Fin o → ℝ) fun h =>
  absurd (congrFun (congrFun (congrFun h 0) 0) 0) (by norm_num)

theorem complemented :
    ¬ Pair.Complemented ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) (· * ·) :=
  Generic.not_complemented (R := Fin m → Fin n → Fin o → ℝ) fun h =>
  absurd (congrFun (congrFun (congrFun h 0) 0) 0) (by norm_num)

theorem non_zero_inversible :
    ¬ ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Pair.NonZeroInversible ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) (· * ·) :=
  fun h => Generic.not_nonZeroInversible (R := Fin 1 → Fin 1 → Fin 2 → ℝ)
    (x := fun _ _ => ![1, 0]) (y := fun _ _ => ![0, 1])
    (fun h => absurd (congrFun (congrFun (congrFun h 0) 0) 0) (by simp)) (fun h => absurd (congrFun (congrFun (congrFun h 0) 0) 1) (by simp))
    (by ext _ _ i; fin_cases i <;> simp) (h 1 1 2)

theorem no_zero_divisors :
    ¬ ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], Pair.NoZeroDivisors ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) (· * ·) :=
  fun h => Generic.not_noZeroDivisors (R := Fin 1 → Fin 1 → Fin 2 → ℝ)
    (x := fun _ _ => ![1, 0]) (y := fun _ _ => ![0, 1])
    (fun h => absurd (congrFun (congrFun (congrFun h 0) 0) 0) (by simp)) (fun h => absurd (congrFun (congrFun (congrFun h 0) 0) 1) (by simp))
    (by ext _ _ i; fin_cases i <;> simp) (h 1 1 2)

theorem modular :
    ¬ Pair.Modular ((· + ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) (· * ·) :=
  Generic.mul_not_modular (R := Fin m → Fin n → Fin o → ℝ) (x := fun _ _ _ => 2) fun h => absurd (congrFun (congrFun (congrFun h 0) 0) 0) (by norm_num)

end pair.tensor_3.oplus_hadamard
