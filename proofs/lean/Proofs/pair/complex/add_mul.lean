import Mathlib.Basic.Complex.Basic
import Odbas.Generic

/-! (ℂ, +, ×) -/

namespace pair.complex.add_mul
open Odbas

theorem left_distributive : Pair.LeftDistributive ((· + ·) : ℂ → ℂ → ℂ) (· * ·) :=
  Generic.distributive_left

theorem right_distributive : Pair.RightDistributive ((· + ·) : ℂ → ℂ → ℂ) (· * ·) :=
  Generic.distributive_right

theorem absorptive : ¬ Pair.Absorptive ((· + ·) : ℂ → ℂ → ℂ) (· * ·) := Generic.not_absorptive

theorem annihilating : Pair.Annihilating ((· + ·) : ℂ → ℂ → ℂ) (· * ·) := Generic.annihilating

theorem non_zero_inversible : Pair.NonZeroInversible ((· + ·) : ℂ → ℂ → ℂ) (· * ·) :=
  Generic.nonZeroInversible

theorem non_trivial : Pair.NonTrivial ((· + ·) : ℂ → ℂ → ℂ) (· * ·) := Generic.nonTrivial

theorem no_zero_divisors : Pair.NoZeroDivisors ((· + ·) : ℂ → ℂ → ℂ) (· * ·) :=
  Generic.noZeroDivisors

end pair.complex.add_mul
