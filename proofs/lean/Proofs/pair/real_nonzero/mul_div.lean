import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (ℝ*, ×, ÷) -/

namespace pair.real_nonzero.mul_div
open Odbas

private noncomputable abbrev two : Additive ℝˣ := Additive.ofMul (Units.mk0 2 two_ne_zero)
private theorem two_ne : two ≠ 0 := fun h => by
  have : (2 : ℝ) = 1 := congrArg (fun x : ℝˣ => x.val) h
  norm_num at this
private theorem four_ne : two + two ≠ 0 := fun h => by
  have : (2 * 2 : ℝ) = 1 := congrArg (fun x : ℝˣ => x.val) h
  norm_num at this

theorem anticommutative : Pair.Anticommutative ((· * ·) : ℝˣ → ℝˣ → ℝˣ) (· / ·) :=
  Generic.sub_anticommutative (G := Additive ℝˣ)

theorem modular : ¬ Pair.Modular ((· * ·) : ℝˣ → ℝˣ → ℝˣ) (· / ·) :=
  Generic.add_sub_not_modular (G := Additive ℝˣ) four_ne

theorem no_zero_divisors : ¬ Pair.NoZeroDivisors ((· * ·) : ℝˣ → ℝˣ → ℝˣ) (· / ·) :=
  Generic.add_sub_not_noZeroDivisors (G := Additive ℝˣ) two_ne

theorem left_distributive : ¬ Pair.LeftDistributive ((· * ·) : ℝˣ → ℝˣ → ℝˣ) (· / ·) :=
  Generic.add_sub_not_leftDistributive (G := Additive ℝˣ) two_ne

theorem right_distributive : ¬ Pair.RightDistributive ((· * ·) : ℝˣ → ℝˣ → ℝˣ) (· / ·) :=
  Generic.add_sub_not_rightDistributive (G := Additive ℝˣ) two_ne

end pair.real_nonzero.mul_div
