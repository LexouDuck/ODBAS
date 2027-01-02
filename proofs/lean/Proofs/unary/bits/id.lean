import Odbas
import Odbas.BitFacts
import Odbas.Bits

/-! (𝔹ⁿ, id) -/

namespace unary.bits.id
open Odbas

theorem well_defined : ∀ (n : ℕ) [NeZero n], Unary.WellDefined (id : Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem closed : ∀ (n : ℕ) [NeZero n], Unary.Closed (id : Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem has_unique_fixed_point :
    ¬ ∀ (n : ℕ) [NeZero n], Unary.HasUniqueFixedPoint (id : Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem identity : ∀ (n : ℕ) [NeZero n], Unary.Identity (id : Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem anti_identity :
    ∀ (n : ℕ) [NeZero n], ¬ Unary.AntiIdentity (id : Odbas.Bits n → Odbas.Bits n) :=
  fun n _ h => by
  have := h (fun _ => true); simp_all [Bits.each, Bits.not, Bits.le, funext_iff]

theorem constant : ¬ ∀ (n : ℕ) [NeZero n], Unary.Constant (id : Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem involutive : ∀ (n : ℕ) [NeZero n], Unary.Involutive (id : Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem idempotent : ∀ (n : ℕ) [NeZero n], Unary.Idempotent (id : Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem unipotent : ¬ ∀ (n : ℕ) [NeZero n], Unary.Unipotent (id : Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem injective : ∀ (n : ℕ) [NeZero n], Unary.Injective (id : Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem has_fixed_point :
    ∀ (n : ℕ) [NeZero n], Unary.HasFixedPoint (id : Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => ⟨Bits.all true, rfl⟩

end unary.bits.id
