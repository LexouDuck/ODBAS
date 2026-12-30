import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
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

theorem non_trivial : Pair.NonTrivial ((· + ·) : ZMod p → ZMod p → ZMod p) (· * ·) :=
  Generic.nonTrivial

theorem no_zero_divisors : Pair.NoZeroDivisors ((· + ·) : ZMod p → ZMod p → ZMod p) (· * ·) :=
  Generic.noZeroDivisors

theorem complemented :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Pair.Complemented ((· + ·) : ZMod p → ZMod p → ZMod p) (· * ·) :=
  fun h => absurd (h 3) (by decide)

theorem modular :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Pair.Modular ((· + ·) : ZMod p → ZMod p → ZMod p) (· * ·) :=
  fun h => absurd (h 3 2 0 1) (by decide)

theorem anticommutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Pair.Anticommutative ((· + ·) : ZMod p → ZMod p → ZMod p) (· * ·) :=
  fun h => absurd (h 3) (by decide)

end pair.fp.add_mul
