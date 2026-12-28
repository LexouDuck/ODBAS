import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Odbas.Generic

/-! (ℚ*, ×, ÷) -/

namespace pair.rat_nonzero.mul_div
open Odbas

theorem anticommutative : Pair.Anticommutative ((· * ·) : ℚˣ → ℚˣ → ℚˣ) (· / ·) :=
  Generic.sub_anticommutative (G := Additive ℚˣ)

end pair.rat_nonzero.mul_div
