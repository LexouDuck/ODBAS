import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (ℂ*, ×, ÷) -/

namespace pair.complex_nonzero.mul_div
open Odbas

private noncomputable abbrev two : Additive ℂˣ := Additive.ofMul (Units.mk0 2 two_ne_zero)
private theorem two_ne : two ≠ 0 := fun h => by
  have : (2 : ℂ) = 1 := congrArg (fun x : ℂˣ => x.val) h
  norm_num at this
private theorem four_ne : two + two ≠ 0 := fun h => by
  have : (2 * 2 : ℂ) = 1 := congrArg (fun x : ℂˣ => x.val) h
  norm_num at this

theorem anticommutative : Pair.Anticommutative ((· * ·) : ℂˣ → ℂˣ → ℂˣ) (· / ·) :=
  Generic.sub_anticommutative (G := Additive ℂˣ)

theorem modular : ¬ Pair.Modular ((· * ·) : ℂˣ → ℂˣ → ℂˣ) (· / ·) :=
  Generic.add_sub_not_modular (G := Additive ℂˣ) four_ne

theorem no_zero_divisors : ¬ Pair.NoZeroDivisors ((· * ·) : ℂˣ → ℂˣ → ℂˣ) (· / ·) :=
  Generic.add_sub_not_noZeroDivisors (G := Additive ℂˣ) two_ne

theorem left_distributive : ¬ Pair.LeftDistributive ((· * ·) : ℂˣ → ℂˣ → ℂˣ) (· / ·) :=
  Generic.add_sub_not_leftDistributive (G := Additive ℂˣ) two_ne

theorem right_distributive : ¬ Pair.RightDistributive ((· * ·) : ℂˣ → ℂˣ → ℂˣ) (· / ·) :=
  Generic.add_sub_not_rightDistributive (G := Additive ℂˣ) two_ne

end pair.complex_nonzero.mul_div
