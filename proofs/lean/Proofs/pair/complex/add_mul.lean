import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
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

theorem anticommutative : ¬ Pair.Anticommutative ((· + ·) : ℂ → ℂ → ℂ) (· * ·) :=
  Generic.not_anticommutative (by norm_num)

theorem complemented : ¬ Pair.Complemented ((· + ·) : ℂ → ℂ → ℂ) (· * ·) :=
  Generic.not_complemented (by norm_num)

theorem modular : ¬ Pair.Modular ((· + ·) : ℂ → ℂ → ℂ) (· * ·) :=
  Generic.mul_not_modular (x := 2) (by norm_num)

end pair.complex.add_mul
