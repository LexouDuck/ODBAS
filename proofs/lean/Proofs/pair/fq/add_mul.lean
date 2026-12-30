import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (𝔽_q, +, ×) -/

namespace pair.fq.add_mul
open Odbas
variable (F : Type) [Field F] [Finite F]
set_option linter.unusedSectionVars false

theorem left_distributive : Pair.LeftDistributive ((· + ·) : F → F → F) (· * ·) :=
  Generic.distributive_left

theorem right_distributive : Pair.RightDistributive ((· + ·) : F → F → F) (· * ·) :=
  Generic.distributive_right

theorem absorptive : ¬ Pair.Absorptive ((· + ·) : F → F → F) (· * ·) := Generic.not_absorptive

theorem annihilating : Pair.Annihilating ((· + ·) : F → F → F) (· * ·) := Generic.annihilating

theorem non_zero_inversible : Pair.NonZeroInversible ((· + ·) : F → F → F) (· * ·) :=
  Generic.nonZeroInversible

theorem non_trivial : Pair.NonTrivial ((· + ·) : F → F → F) (· * ·) := Generic.nonTrivial

theorem no_zero_divisors : Pair.NoZeroDivisors ((· + ·) : F → F → F) (· * ·) :=
  Generic.noZeroDivisors

theorem complemented :
    ¬ ∀ (F : Type) [Field F] [Finite F], Pair.Complemented ((· + ·) : F → F → F) (· * ·) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance) (by decide)

theorem modular :
    ¬ ∀ (F : Type) [Field F] [Finite F], Pair.Modular ((· + ·) : F → F → F) (· * ·) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance 2 0 1) (by decide)

theorem anticommutative :
    ¬ ∀ (F : Type) [Field F] [Finite F], Pair.Anticommutative ((· + ·) : F → F → F) (· * ·) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance) (by decide)

end pair.fq.add_mul
