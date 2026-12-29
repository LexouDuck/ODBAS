import Odbas.Octonions

/-! (𝕊, +) -/

namespace pair.sedenion.add_mul
open Odbas

theorem left_distributive :
    Odbas.Pair.LeftDistributive ((· + ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) (· * ·) :=
  Generic.distributive_left

theorem right_distributive :
    Odbas.Pair.RightDistributive ((· + ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) (· * ·) :=
  Generic.distributive_right

theorem absorptive :
    ¬ Odbas.Pair.Absorptive ((· + ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) (· * ·) :=
  Generic.not_absorptive

theorem modular :
    ¬ Odbas.Pair.Modular ((· + ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) (· * ·) :=
  Generic.mul_not_modular Hypercomplex.square_ne

theorem annihilating :
    Odbas.Pair.Annihilating ((· + ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) (· * ·) :=
  Generic.annihilating

theorem anticommutative :
    ¬ Odbas.Pair.Anticommutative ((· + ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) (· * ·) :=
  Generic.not_anticommutative Hypercomplex.two_ne

theorem non_zero_inversible :
    Odbas.Pair.NonZeroInversible ((· + ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) (· * ·) :=
  Hypercomplex.nonZeroInversible

theorem non_trivial :
    Odbas.Pair.NonTrivial ((· + ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) (· * ·) :=
  Generic.nonTrivial

theorem no_zero_divisors :
    ¬ Odbas.Pair.NoZeroDivisors ((· + ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) (· * ·) :=
  Generic.not_noZeroDivisors Sedenion.y_ne Sedenion.z_ne Sedenion.y_mul_z

theorem complemented :
    ¬ Odbas.Pair.Complemented ((· + ·) : Odbas.Sedenion → Odbas.Sedenion → Odbas.Sedenion) (· * ·) :=
  Generic.not_complemented Hypercomplex.two_ne

end pair.sedenion.add_mul
