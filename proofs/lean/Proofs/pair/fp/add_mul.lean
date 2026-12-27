import Mathlib.Algebra.Field.ZMod
import Odbas.Generic

/-! (𝔽ₚ, +, ×) -/

namespace pair.fp.add_mul
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem left_distributive : Pair.LeftDistributive ((· + ·) : ZMod p → ZMod p → ZMod p) (· * ·) :=
  Generic.distributive_left

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : ZMod p → ZMod p → ZMod p) (· * ·) :=
  Generic.distributive_right

theorem absorptive : ¬ Pair.Absorptive ((· + ·) : ZMod p → ZMod p → ZMod p) (· * ·) :=
  Generic.not_absorptive

theorem annihilating : Pair.Annihilating ((· + ·) : ZMod p → ZMod p → ZMod p) (· * ·) :=
  Generic.annihilating

theorem non_zero_inversible :
    Pair.NonZeroInversible ((· + ·) : ZMod p → ZMod p → ZMod p) (· * ·) :=
  Generic.nonZeroInversible

end pair.fp.add_mul
