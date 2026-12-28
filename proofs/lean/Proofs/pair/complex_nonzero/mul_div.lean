import Mathlib.Basic.Complex.Basic
import Odbas.Generic

/-! (ℂ*, ×, ÷) -/

namespace pair.complex_nonzero.mul_div
open Odbas

theorem anticommutative : Pair.Anticommutative ((· * ·) : ℂˣ → ℂˣ → ℂˣ) (· / ·) :=
  Generic.sub_anticommutative (G := Additive ℂˣ)

end pair.complex_nonzero.mul_div
