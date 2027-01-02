import Odbas
import Odbas.BitFacts
import Odbas.Bits

/-! (𝔹ⁿ, ∨, ∧) -/

namespace pair.bits.or_and
open Odbas

theorem left_distributive :
    ∀ (n : ℕ) [NeZero n], Pair.LeftDistributive (Odbas.Bits.each Bool.or : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) (Odbas.Bits.each Bool.and) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem right_distributive :
    ∀ (n : ℕ) [NeZero n], Pair.RightDistributive (Odbas.Bits.each Bool.or : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) (Odbas.Bits.each Bool.and) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem absorptive :
    ∀ (n : ℕ) [NeZero n], Pair.Absorptive (Odbas.Bits.each Bool.or : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) (Odbas.Bits.each Bool.and) :=
  fun n _ => Bounded.Both.absorptive

theorem modular :
    ∀ (n : ℕ) [NeZero n], Pair.Modular (Odbas.Bits.each Bool.or : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) (Odbas.Bits.each Bool.and) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem annihilating :
    ∀ (n : ℕ) [NeZero n], Pair.Annihilating (Odbas.Bits.each Bool.or : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) (Odbas.Bits.each Bool.and) :=
  fun n _ => Bounded.Both.annihilating

theorem anticommutative :
    ∀ (n : ℕ) [NeZero n], ¬ Pair.Anticommutative (Odbas.Bits.each Bool.or : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) (Odbas.Bits.each Bool.and) :=
  fun n _ => Bounded.Both.not_anticommutative Bits.ne

theorem non_trivial :
    ∀ (n : ℕ) [NeZero n], Pair.NonTrivial (Odbas.Bits.each Bool.or : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) (Odbas.Bits.each Bool.and) :=
  fun n _ => ⟨⊥, ⊤, Bits.or.neutral, Bits.and.neutral, Bits.ne'⟩

theorem no_zero_divisors :
    ¬ ∀ (n : ℕ) [NeZero n], Pair.NoZeroDivisors (Odbas.Bits.each Bool.or : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) (Odbas.Bits.each Bool.and) :=
  fun h => by
  obtain ⟨z, n, k⟩ := h 2
  obtain rfl : z = ⊥ := (Bits.or.neutral z).2.symm.trans (n _).1
  exact absurd (k (fun i => i = 0) (fun i => i = 1)) (by decide)

theorem complemented :
    ∀ (n : ℕ) [NeZero n], Pair.Complemented (Odbas.Bits.each Bool.or : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) (Odbas.Bits.each Bool.and) :=
  fun n _ => ⟨⊥, ⊤, Bits.or.neutral, Bits.and.neutral, fun a => ⟨Bits.not a, by funext i; simp [Bits.each, Bits.not], by funext i; simp [Bits.each, Bits.not]⟩⟩

end pair.bits.or_and
