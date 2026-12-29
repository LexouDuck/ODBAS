import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Generic

/-! (ℕ, +, ×) -/

namespace pair.nat.add_mul
open Odbas Odbas.Pair

theorem left_distributive : LeftDistributive Nat.add Nat.mul := by intros; grind
theorem right_distributive : RightDistributive Nat.add Nat.mul := by intros; grind
theorem absorptive : ¬ Absorptive Nat.add Nat.mul := fun h => absurd (h 1 1) (by decide)
theorem annihilating : Annihilating Nat.add Nat.mul := by intros; grind

theorem non_zero_inversible : ¬ NonZeroInversible Nat.add Nat.mul := by
  intro ⟨z, e, _, hz, he, h⟩
  have z0 : z = 0 := (hz 0).1
  have e1 : e = 1 := (Nat.mul_one e).symm.trans (he 1).1
  subst z0 e1
  have ⟨b, hb, _⟩ := h 2 (by decide)
  have : 2 * b = 1 := hb
  omega
theorem non_trivial : NonTrivial Nat.add Nat.mul :=
  ⟨0, 1, fun a => ⟨Nat.add_zero a, Nat.zero_add a⟩, fun a => ⟨Nat.mul_one a, Nat.one_mul a⟩, by decide⟩
theorem no_zero_divisors : NoZeroDivisors Nat.add Nat.mul :=
  ⟨0, fun a => ⟨Nat.add_zero a, Nat.zero_add a⟩, fun _ _ => Nat.mul_eq_zero.mp⟩

theorem modular : ¬ Pair.Modular Nat.add Nat.mul := fun h => absurd (h 2 0 1) (by decide)

theorem anticommutative : ¬ Pair.Anticommutative Nat.add Nat.mul := fun ⟨z, h, g⟩ => by
  have h0 : z + 0 = 0 := (h 0).2
  have h1 : 1 * 1 + 1 * 1 = z := g 1 1
  omega

theorem complemented : ¬ Pair.Complemented Nat.add Nat.mul := fun ⟨z, e, _, he, h⟩ => by
  have e1 : 1 * e = 1 := (he 1).1
  obtain ⟨b, h1, _⟩ := h 2
  have : 2 + b = e := h1
  omega

end pair.nat.add_mul
