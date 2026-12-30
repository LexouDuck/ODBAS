import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Generic

/-! (ℤ, +, ×) -/

namespace pair.int.add_mul
open Odbas Odbas.Pair

theorem left_distributive : LeftDistributive Int.add Int.mul := by intros; grind
theorem right_distributive : RightDistributive Int.add Int.mul := by intros; grind
theorem absorptive : ¬ Absorptive Int.add Int.mul := fun h => absurd (h 1 1) (by decide)
theorem annihilating : Annihilating Int.add Int.mul := by intros; grind

theorem non_zero_inversible : ¬ NonZeroInversible Int.add Int.mul := by
  intro ⟨z, e, _, hz, he, h⟩
  have z0 : z = 0 := (Int.add_zero z).symm.trans (hz 0).1
  have e1 : e = 1 := (Int.mul_one e).symm.trans (he 1).1
  subst z0 e1
  have ⟨b, hb, _⟩ := h 2 (by decide)
  have : 2 * b = 1 := hb
  omega
theorem non_trivial : NonTrivial Int.add Int.mul :=
  ⟨0, 1, fun a => ⟨Int.add_zero a, Int.zero_add a⟩, fun a => ⟨Int.mul_one a, Int.one_mul a⟩, by decide⟩
theorem no_zero_divisors : NoZeroDivisors Int.add Int.mul :=
  ⟨0, fun a => ⟨Int.add_zero a, Int.zero_add a⟩, fun _ _ => Int.mul_eq_zero.mp⟩

theorem anticommutative : ¬ Pair.Anticommutative Int.add Int.mul :=
  Generic.not_anticommutative (by norm_num)

theorem complemented : ¬ Pair.Complemented Int.add Int.mul :=
  Generic.not_complemented (by norm_num)

theorem modular : ¬ Pair.Modular Int.add Int.mul := fun h => absurd (h 2 0 1) (by decide)

end pair.int.add_mul
