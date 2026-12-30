import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (ℝ, +, ×) -/

namespace pair.real.add_mul
open Odbas

theorem left_distributive : Pair.LeftDistributive ((· + ·) : ℝ → ℝ → ℝ) (· * ·) :=
  Generic.distributive_left

theorem right_distributive : Pair.RightDistributive ((· + ·) : ℝ → ℝ → ℝ) (· * ·) :=
  Generic.distributive_right

theorem absorptive : ¬ Pair.Absorptive ((· + ·) : ℝ → ℝ → ℝ) (· * ·) := Generic.not_absorptive

theorem annihilating : Pair.Annihilating ((· + ·) : ℝ → ℝ → ℝ) (· * ·) := Generic.annihilating

theorem non_zero_inversible : Pair.NonZeroInversible ((· + ·) : ℝ → ℝ → ℝ) (· * ·) :=
  Generic.nonZeroInversible

theorem non_trivial : Pair.NonTrivial ((· + ·) : ℝ → ℝ → ℝ) (· * ·) := Generic.nonTrivial

theorem no_zero_divisors : Pair.NoZeroDivisors ((· + ·) : ℝ → ℝ → ℝ) (· * ·) :=
  Generic.noZeroDivisors

theorem anticommutative : ¬ Pair.Anticommutative ((· + ·) : ℝ → ℝ → ℝ) (· * ·) :=
  Generic.not_anticommutative (by norm_num)

theorem complemented : ¬ Pair.Complemented ((· + ·) : ℝ → ℝ → ℝ) (· * ·) :=
  Generic.not_complemented (by norm_num)

theorem modular : ¬ Pair.Modular ((· + ·) : ℝ → ℝ → ℝ) (· * ·) :=
  Generic.mul_not_modular (x := 2) (by norm_num)

end pair.real.add_mul
