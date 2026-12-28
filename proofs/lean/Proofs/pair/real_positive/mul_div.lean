import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Basic.Real.Basic
import Odbas.Generic

/-! (ℝ⁺*, ×, ÷) -/

namespace pair.real_positive.mul_div
open Odbas

theorem anticommutative :
    Pair.Anticommutative ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) (· / ·) :=
  Generic.sub_anticommutative (G := Additive {x : ℝ // 0 < x})

end pair.real_positive.mul_div
