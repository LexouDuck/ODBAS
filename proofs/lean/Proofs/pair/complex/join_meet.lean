import Mathlib.Basic.Complex.Basic
import Odbas.Lattices
import Odbas.Generic

/-! (ℂ, ∨, ∧), on ℂ seen as ℝ²: a + bi is (a, b) -/

namespace pair.complex.join_meet
open Odbas

theorem left_distributive : Pair.LeftDistributive ((· ⊔ ·) : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) (· ⊓ ·) :=
  Lattices.distributive

theorem absorptive : Pair.Absorptive ((· ⊔ ·) : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) (· ⊓ ·) :=
  Lattices.absorptive

end pair.complex.join_meet
