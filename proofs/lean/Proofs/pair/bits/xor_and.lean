import Odbas
import Odbas.BitFacts
import Odbas.Bits

/-! (𝔹ⁿ, ⊻, ∧) -/

namespace pair.bits.xor_and
open Odbas

theorem left_distributive :
    ∀ (n : ℕ) [NeZero n], Pair.LeftDistributive (Odbas.Bits.each Bool.xor : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) (Odbas.Bits.each Bool.and) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem right_distributive :
    ∀ (n : ℕ) [NeZero n], Pair.RightDistributive (Odbas.Bits.each Bool.xor : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) (Odbas.Bits.each Bool.and) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem modular :
    ∀ (n : ℕ) [NeZero n], Pair.Modular (Odbas.Bits.each Bool.xor : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) (Odbas.Bits.each Bool.and) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem annihilating :
    ∀ (n : ℕ) [NeZero n], Pair.Annihilating (Odbas.Bits.each Bool.xor : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) (Odbas.Bits.each Bool.and) :=
  fun n _ => ⟨⊥, fun a => ⟨(Bits.xor.neutral a).symm, Bits.and.takes a, Bounded.taken Bits.and a⟩⟩

theorem anticommutative :
    ∀ (n : ℕ) [NeZero n], Pair.Anticommutative (Odbas.Bits.each Bool.xor : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) (Odbas.Bits.each Bool.and) :=
  fun n _ => ⟨⊥, Bits.xor.neutral, fun a b => by funext i; simp only [Bits.each, Pi.bot_apply, bot_eq_false]; grind⟩

theorem non_trivial :
    ∀ (n : ℕ) [NeZero n], Pair.NonTrivial (Odbas.Bits.each Bool.xor : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) (Odbas.Bits.each Bool.and) :=
  fun n _ => ⟨⊥, ⊤, Bits.xor.neutral, Bits.and.neutral, Bits.ne'⟩

theorem no_zero_divisors :
    ¬ ∀ (n : ℕ) [NeZero n], Pair.NoZeroDivisors (Odbas.Bits.each Bool.xor : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) (Odbas.Bits.each Bool.and) :=
  fun h => by
  obtain ⟨z, n, k⟩ := h 2
  obtain rfl : z = ⊥ := (Bits.xor.neutral z).2.symm.trans (n _).1
  exact absurd (k (fun i => i = 0) (fun i => i = 1)) (by decide)

theorem complemented :
    ∀ (n : ℕ) [NeZero n], Pair.Complemented (Odbas.Bits.each Bool.xor : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) (Odbas.Bits.each Bool.and) :=
  fun n _ => ⟨⊥, ⊤, Bits.xor.neutral, Bits.and.neutral, fun a => ⟨Bits.not a, by funext i; simp [Bits.each, Bits.not], by funext i; simp [Bits.each, Bits.not]⟩⟩

end pair.bits.xor_and
