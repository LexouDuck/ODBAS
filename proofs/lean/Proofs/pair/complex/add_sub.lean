import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic

/-! (ℂ, +, −) -/

namespace pair.complex.add_sub
open Odbas

theorem left_distributive : ¬ Pair.LeftDistributive ((· + ·) : ℂ → ℂ → ℂ) (· - ·) :=
  fun h => absurd (h 1 0) (by norm_num)
theorem right_distributive : ¬ Pair.RightDistributive ((· + ·) : ℂ → ℂ → ℂ) (· - ·) :=
  fun h => absurd (h 1 0) (by norm_num)
theorem absorptive : ¬ Pair.Absorptive ((· + ·) : ℂ → ℂ → ℂ) (· - ·) :=
  fun h => absurd (h 0 1) (by norm_num)
theorem anticommutative : Pair.Anticommutative ((· + ·) : ℂ → ℂ → ℂ) (· - ·) :=
  Generic.sub_anticommutative

theorem modular : ¬ Pair.Modular ((· + ·) : ℂ → ℂ → ℂ) (· - ·) :=
  Generic.add_sub_not_modular (x := 1) (by norm_num)

theorem no_zero_divisors : ¬ Pair.NoZeroDivisors ((· + ·) : ℂ → ℂ → ℂ) (· - ·) :=
  Generic.add_sub_not_noZeroDivisors one_ne_zero

end pair.complex.add_sub
