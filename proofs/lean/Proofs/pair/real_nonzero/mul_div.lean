import Mathlib.Basic.Real.Basic
import Odbas.Generic

/-! (ℝ*, ×, ÷) -/

namespace pair.real_nonzero.mul_div
open Odbas

theorem anticommutative : Pair.Anticommutative ((· * ·) : ℝˣ → ℝˣ → ℝˣ) (· / ·) :=
  Generic.sub_anticommutative (G := Additive ℝˣ)

end pair.real_nonzero.mul_div
