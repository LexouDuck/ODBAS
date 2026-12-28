import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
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

end pair.quaternion.add_mul
