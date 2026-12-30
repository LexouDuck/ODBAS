import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (ℚ*, ×, ÷) -/

namespace pair.rat_nonzero.mul_div
open Odbas

private abbrev two : Additive ℚˣ := Additive.ofMul (Units.mk0 2 two_ne_zero)
private theorem two_ne : two ≠ 0 := fun h => by
  have : (2 : ℚ) = 1 := congrArg (fun x : ℚˣ => x.val) h
  norm_num at this
private theorem four_ne : two + two ≠ 0 := fun h => by
  have : (2 * 2 : ℚ) = 1 := congrArg (fun x : ℚˣ => x.val) h
  norm_num at this

theorem anticommutative : Pair.Anticommutative ((· * ·) : ℚˣ → ℚˣ → ℚˣ) (· / ·) :=
  Generic.sub_anticommutative (G := Additive ℚˣ)

theorem modular : ¬ Pair.Modular ((· * ·) : ℚˣ → ℚˣ → ℚˣ) (· / ·) :=
  Generic.add_sub_not_modular (G := Additive ℚˣ) four_ne

theorem no_zero_divisors : ¬ Pair.NoZeroDivisors ((· * ·) : ℚˣ → ℚˣ → ℚˣ) (· / ·) :=
  Generic.add_sub_not_noZeroDivisors (G := Additive ℚˣ) two_ne

theorem left_distributive : ¬ Pair.LeftDistributive ((· * ·) : ℚˣ → ℚˣ → ℚˣ) (· / ·) :=
  Generic.add_sub_not_leftDistributive (G := Additive ℚˣ) two_ne

theorem right_distributive : ¬ Pair.RightDistributive ((· * ·) : ℚˣ → ℚˣ → ℚˣ) (· / ·) :=
  Generic.add_sub_not_rightDistributive (G := Additive ℚˣ) two_ne

end pair.rat_nonzero.mul_div
