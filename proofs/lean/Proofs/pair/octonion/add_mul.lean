import Odbas.Octonions

/-! (𝕆, +) -/

namespace pair.octonion.add_mul
open Odbas

theorem left_distributive :
    Odbas.Pair.LeftDistributive ((· + ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) (· * ·) :=
  Generic.distributive_left

theorem right_distributive :
    Odbas.Pair.RightDistributive ((· + ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) (· * ·) :=
  Generic.distributive_right

theorem absorptive :
    ¬ Odbas.Pair.Absorptive ((· + ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) (· * ·) :=
  Generic.not_absorptive

theorem modular :
    ¬ Odbas.Pair.Modular ((· + ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) (· * ·) :=
  Generic.mul_not_modular Hypercomplex.square_ne

theorem annihilating :
    Odbas.Pair.Annihilating ((· + ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) (· * ·) :=
  Generic.annihilating

theorem anticommutative :
    ¬ Odbas.Pair.Anticommutative ((· + ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) (· * ·) :=
  Generic.not_anticommutative Hypercomplex.two_ne

theorem non_zero_inversible :
    Odbas.Pair.NonZeroInversible ((· + ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) (· * ·) :=
  Hypercomplex.nonZeroInversible

theorem non_trivial :
    Odbas.Pair.NonTrivial ((· + ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) (· * ·) :=
  Generic.nonTrivial

theorem no_zero_divisors :
    Odbas.Pair.NoZeroDivisors ((· + ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) (· * ·) :=
  Generic.noZeroDivisors

theorem complemented :
    ¬ Odbas.Pair.Complemented ((· + ·) : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion) (· * ·) :=
  Generic.not_complemented Hypercomplex.two_ne

end pair.octonion.add_mul
