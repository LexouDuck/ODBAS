import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Algebra.Order.Ring.Rat
import Odbas.Generic

/-! (ℚ⁺*, ×, ÷) -/

namespace pair.rat_positive.mul_div
open Odbas

theorem anticommutative :
    Pair.Anticommutative ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) (· / ·) :=
  Generic.sub_anticommutative (G := Additive {x : ℚ // 0 < x})

end pair.rat_positive.mul_div
