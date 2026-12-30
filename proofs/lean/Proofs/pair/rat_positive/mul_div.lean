import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (ℚ⁺*, ×, ÷) -/

namespace pair.rat_positive.mul_div
open Odbas

private abbrev two : Additive {x : ℚ // 0 < x} := Additive.ofMul (⟨2, two_pos⟩)
private theorem two_ne : two ≠ 0 := fun h => by
  have : (2 : ℚ) = 1 := congrArg (fun x : {x : ℚ // 0 < x} => x.val) h
  norm_num at this
private theorem four_ne : two + two ≠ 0 := fun h => by
  have : (2 * 2 : ℚ) = 1 := congrArg (fun x : {x : ℚ // 0 < x} => x.val) h
  norm_num at this

theorem anticommutative :
    Pair.Anticommutative ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) (· / ·) :=
  Generic.sub_anticommutative (G := Additive {x : ℚ // 0 < x})

theorem modular :
    ¬ Pair.Modular ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) (· / ·) :=
  Generic.add_sub_not_modular (G := Additive {x : ℚ // 0 < x}) four_ne

theorem no_zero_divisors :
    ¬ Pair.NoZeroDivisors ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) (· / ·) :=
  Generic.add_sub_not_noZeroDivisors (G := Additive {x : ℚ // 0 < x}) two_ne

theorem left_distributive :
    ¬ Pair.LeftDistributive ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) (· / ·) :=
  Generic.add_sub_not_leftDistributive (G := Additive {x : ℚ // 0 < x}) two_ne

theorem right_distributive :
    ¬ Pair.RightDistributive ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) (· / ·) :=
  Generic.add_sub_not_rightDistributive (G := Additive {x : ℚ // 0 < x}) two_ne

end pair.rat_positive.mul_div
