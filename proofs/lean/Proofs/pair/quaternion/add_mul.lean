import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (ℍ, +, ×) -/

namespace pair.quaternion.add_mul
open Odbas

theorem left_distributive :
    Pair.LeftDistributive ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) (· * ·) :=
  Generic.distributive_left

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) (· * ·) :=
  Generic.distributive_right

theorem absorptive :
    ¬ Pair.Absorptive ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) (· * ·) :=
  Generic.not_absorptive

theorem annihilating :
    Pair.Annihilating ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) (· * ·) :=
  Generic.annihilating

theorem non_zero_inversible :
    Pair.NonZeroInversible ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) (· * ·) :=
  Generic.nonZeroInversible

theorem non_trivial :
    Pair.NonTrivial ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) (· * ·) :=
  Generic.nonTrivial

theorem no_zero_divisors :
    Pair.NoZeroDivisors ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) (· * ·) :=
  Generic.noZeroDivisors

theorem anticommutative :
    ¬ Pair.Anticommutative ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) (· * ·) :=
  Generic.not_anticommutative fun h => absurd (congrArg QuaternionAlgebra.re h) (by norm_num)

theorem complemented :
    ¬ Pair.Complemented ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) (· * ·) :=
  Generic.not_complemented fun h => absurd (congrArg QuaternionAlgebra.re h) (by norm_num)

theorem modular : ¬ Pair.Modular ((· + ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) (· * ·) :=
  Generic.mul_not_modular (x := 2) fun h => absurd (congrArg QuaternionAlgebra.re h) (by norm_num)

end pair.quaternion.add_mul
