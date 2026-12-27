import Mathlib.NumberTheory.Padics.PadicNumbers
import Odbas.Generic

/-! (ℚₚ, +, ×) -/

namespace pair.padic_rat.add_mul
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem left_distributive :
    Pair.LeftDistributive ((· + ·) : Padic p → Padic p → Padic p) (· * ·) :=
  Generic.distributive_left

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : Padic p → Padic p → Padic p) (· * ·) :=
  Generic.distributive_right

theorem absorptive : ¬ Pair.Absorptive ((· + ·) : Padic p → Padic p → Padic p) (· * ·) :=
  Generic.not_absorptive

theorem annihilating : Pair.Annihilating ((· + ·) : Padic p → Padic p → Padic p) (· * ·) :=
  Generic.annihilating

theorem non_zero_inversible :
    Pair.NonZeroInversible ((· + ·) : Padic p → Padic p → Padic p) (· * ·) :=
  Generic.nonZeroInversible

end pair.padic_rat.add_mul
