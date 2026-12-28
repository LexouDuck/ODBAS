import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic

/-! (ℝ, +, −) -/

namespace pair.real.add_sub
open Odbas

theorem left_distributive : ¬ Pair.LeftDistributive ((· + ·) : ℝ → ℝ → ℝ) (· - ·) :=
  fun h => absurd (h 1 0) (by norm_num)
theorem right_distributive : ¬ Pair.RightDistributive ((· + ·) : ℝ → ℝ → ℝ) (· - ·) :=
  fun h => absurd (h 1 0) (by norm_num)
theorem absorptive : ¬ Pair.Absorptive ((· + ·) : ℝ → ℝ → ℝ) (· - ·) :=
  fun h => absurd (h 0 1) (by norm_num)
theorem anticommutative : Pair.Anticommutative ((· + ·) : ℝ → ℝ → ℝ) (· - ·) :=
  Generic.sub_anticommutative

end pair.real.add_sub
