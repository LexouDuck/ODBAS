import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (ℤₚ, +, ×) -/

namespace pair.padic_int.add_mul
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem left_distributive :
    Pair.LeftDistributive ((· + ·) : PadicInt p → PadicInt p → PadicInt p) (· * ·) :=
  Generic.distributive_left

theorem right_distributive :
    Pair.RightDistributive ((· + ·) : PadicInt p → PadicInt p → PadicInt p) (· * ·) :=
  Generic.distributive_right

theorem absorptive : ¬ Pair.Absorptive ((· + ·) : PadicInt p → PadicInt p → PadicInt p) (· * ·) :=
  Generic.not_absorptive

theorem annihilating :
    Pair.Annihilating ((· + ·) : PadicInt p → PadicInt p → PadicInt p) (· * ·) :=
  Generic.annihilating

theorem non_zero_inversible :
    ¬ Pair.NonZeroInversible ((· + ·) : PadicInt p → PadicInt p → PadicInt p) (· * ·) :=
  fun ⟨z, e, _, hz, he, inv⟩ => by
  have z0 : z = 0 := by simpa using (hz 0).1
  have e1 : e = 1 := by simpa using (he 1).1
  subst z0 e1
  -- p is not zero, yet it has no inverse
  obtain ⟨b, hb, _⟩ := inv p (NeZero.ne _)
  exact PadicInt.p_nonunit (IsUnit.of_mul_eq_one b hb)

theorem non_trivial : Pair.NonTrivial ((· + ·) : PadicInt p → PadicInt p → PadicInt p) (· * ·) :=
  Generic.nonTrivial

theorem no_zero_divisors :
    Pair.NoZeroDivisors ((· + ·) : PadicInt p → PadicInt p → PadicInt p) (· * ·) :=
  Generic.noZeroDivisors

theorem anticommutative :
    ¬ Pair.Anticommutative ((· + ·) : PadicInt p → PadicInt p → PadicInt p) (· * ·) :=
  Generic.not_anticommutative (by norm_num)

theorem complemented :
    ¬ Pair.Complemented ((· + ·) : PadicInt p → PadicInt p → PadicInt p) (· * ·) :=
  Generic.not_complemented (by norm_num)

theorem modular : ¬ Pair.Modular ((· + ·) : PadicInt p → PadicInt p → PadicInt p) (· * ·) :=
  Generic.mul_not_modular (x := 2) (by norm_num)

end pair.padic_int.add_mul
