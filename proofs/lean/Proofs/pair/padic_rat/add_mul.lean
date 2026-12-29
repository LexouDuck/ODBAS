import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (ℚₚ, +, ×) -/

namespace pair.padic_rat.add_mul
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem left_distributive :
    Pair.LeftDistributive ((· + ·) : Padic p → Padic p → Padic p) (· * ·) :=
  Generic.distributive_left

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : Padic p → Padic p → Padic p) (· * ·) :=
  Generic.distributive_right

theorem absorptive : ¬ Pair.Absorptive ((· + ·) : Padic p → Padic p → Padic p) (· * ·) :=
  Generic.not_absorptive

theorem annihilating : Pair.Annihilating ((· + ·) : Padic p → Padic p → Padic p) (· * ·) :=
  Generic.annihilating

theorem non_zero_inversible :
    Pair.NonZeroInversible ((· + ·) : Padic p → Padic p → Padic p) (· * ·) :=
  Generic.nonZeroInversible

theorem non_trivial : Pair.NonTrivial ((· + ·) : Padic p → Padic p → Padic p) (· * ·) :=
  Generic.nonTrivial

theorem no_zero_divisors : Pair.NoZeroDivisors ((· + ·) : Padic p → Padic p → Padic p) (· * ·) :=
  Generic.noZeroDivisors

theorem anticommutative :
    ¬ Pair.Anticommutative ((· + ·) : Padic p → Padic p → Padic p) (· * ·) :=
  Generic.not_anticommutative (by norm_num)

theorem complemented : ¬ Pair.Complemented ((· + ·) : Padic p → Padic p → Padic p) (· * ·) :=
  Generic.not_complemented (by norm_num)

theorem modular : ¬ Pair.Modular ((· + ·) : Padic p → Padic p → Padic p) (· * ·) :=
  Generic.mul_not_modular (x := 2) (by norm_num)

end pair.padic_rat.add_mul
