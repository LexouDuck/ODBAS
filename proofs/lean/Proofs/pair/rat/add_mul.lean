import Mathlib.Algebra.Field.Rat
import Odbas.Generic

/-! (ℚ, +, ×) -/

namespace pair.rat.add_mul
open Odbas

theorem left_distributive : Pair.LeftDistributive ((· + ·) : ℚ → ℚ → ℚ) (· * ·) :=
  Generic.distributive_left

theorem right_distributive : Pair.RightDistributive ((· + ·) : ℚ → ℚ → ℚ) (· * ·) :=
  Generic.distributive_right

theorem absorptive : ¬ Pair.Absorptive ((· + ·) : ℚ → ℚ → ℚ) (· * ·) := Generic.not_absorptive

theorem annihilating : Pair.Annihilating ((· + ·) : ℚ → ℚ → ℚ) (· * ·) := Generic.annihilating

theorem non_zero_inversible : Pair.NonZeroInversible ((· + ·) : ℚ → ℚ → ℚ) (· * ·) :=
  Generic.nonZeroInversible

theorem non_trivial : Pair.NonTrivial ((· + ·) : ℚ → ℚ → ℚ) (· * ·) := Generic.nonTrivial

theorem no_zero_divisors : Pair.NoZeroDivisors ((· + ·) : ℚ → ℚ → ℚ) (· * ·) :=
  Generic.noZeroDivisors

end pair.rat.add_mul
