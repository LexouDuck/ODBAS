import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic

/-! (ℚ, +, −) -/

namespace pair.rat.add_sub
open Odbas

theorem left_distributive : ¬ Pair.LeftDistributive ((· + ·) : ℚ → ℚ → ℚ) (· - ·) :=
  fun h => absurd (h 1 0) (by norm_num)
theorem right_distributive : ¬ Pair.RightDistributive ((· + ·) : ℚ → ℚ → ℚ) (· - ·) :=
  fun h => absurd (h 1 0) (by norm_num)
theorem absorptive : ¬ Pair.Absorptive ((· + ·) : ℚ → ℚ → ℚ) (· - ·) :=
  fun h => absurd (h 0 1) (by norm_num)
theorem anticommutative : Pair.Anticommutative ((· + ·) : ℚ → ℚ → ℚ) (· - ·) :=
  Generic.sub_anticommutative

theorem modular : ¬ Pair.Modular ((· + ·) : ℚ → ℚ → ℚ) (· - ·) :=
  Generic.add_sub_not_modular (x := 1) (by norm_num)

theorem no_zero_divisors : ¬ Pair.NoZeroDivisors ((· + ·) : ℚ → ℚ → ℚ) (· - ·) :=
  Generic.add_sub_not_noZeroDivisors one_ne_zero

end pair.rat.add_sub
