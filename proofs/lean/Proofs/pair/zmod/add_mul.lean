import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (ℤ/nℤ, +, ×) -/

namespace pair.zmod.add_mul
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

theorem left_distributive : Pair.LeftDistributive ((· + ·) : ZMod n → ZMod n → ZMod n) (· * ·) :=
  Generic.distributive_left

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : ZMod n → ZMod n → ZMod n) (· * ·) :=
  Generic.distributive_right

theorem absorptive :
    ¬ ∀ (n : ℕ) [NeZero n], Pair.Absorptive ((· + ·) : ZMod n → ZMod n → ZMod n) (· * ·) :=
  fun h => absurd (h 3) (by decide)

theorem annihilating : Pair.Annihilating ((· + ·) : ZMod n → ZMod n → ZMod n) (· * ·) :=
  Generic.annihilating

theorem non_zero_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Pair.NonZeroInversible ((· + ·) : ZMod n → ZMod n → ZMod n) (· * ·) :=
  fun h => absurd (h 4) (by decide)

theorem non_trivial :
    ¬ ∀ (n : ℕ) [NeZero n], Pair.NonTrivial ((· + ·) : ZMod n → ZMod n → ZMod n) (· * ·) :=
  fun h => absurd (h 1) (by decide)

theorem non_trivial_except :
    ∀ (n : ℕ) [NeZero n], n ≠ 1 → Pair.NonTrivial ((· + ·) : ZMod n → ZMod n → ZMod n) (· * ·) :=
  fun n _ h => by
  have : Fact (1 < n) := ⟨by have := NeZero.ne n; omega⟩
  exact Generic.nonTrivial

theorem no_zero_divisors :
    ¬ ∀ (n : ℕ) [NeZero n], Pair.NoZeroDivisors ((· + ·) : ZMod n → ZMod n → ZMod n) (· * ·) :=
  fun h => absurd (h 4) (by decide)

theorem complemented :
    ¬ ∀ (n : ℕ) [NeZero n], Pair.Complemented ((· + ·) : ZMod n → ZMod n → ZMod n) (· * ·) :=
  fun h => absurd (h 4) (by decide)

theorem modular :
    ¬ ∀ (n : ℕ) [NeZero n], Pair.Modular ((· + ·) : ZMod n → ZMod n → ZMod n) (· * ·) :=
  fun h => absurd (h 3 2 0 1) (by decide)

theorem anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Pair.Anticommutative ((· + ·) : ZMod n → ZMod n → ZMod n) (· * ·) :=
  fun h => absurd (h 3) (by decide)

end pair.zmod.add_mul
