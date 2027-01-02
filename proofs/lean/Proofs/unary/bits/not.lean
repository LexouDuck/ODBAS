import Odbas
import Odbas.BitFacts
import Odbas.Bits

/-! (𝔹ⁿ, ¬…) -/

namespace unary.bits.not
open Odbas

theorem well_defined :
    ∀ (n : ℕ) [NeZero n], Unary.WellDefined (Odbas.Bits.not : Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem closed : ∀ (n : ℕ) [NeZero n], Unary.Closed (Odbas.Bits.not : Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem has_fixed_point :
    ¬ ∀ (n : ℕ) [NeZero n], Unary.HasFixedPoint (Odbas.Bits.not : Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem has_unique_fixed_point :
    ¬ ∀ (n : ℕ) [NeZero n], Unary.HasUniqueFixedPoint (Odbas.Bits.not : Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem identity :
    ¬ ∀ (n : ℕ) [NeZero n], Unary.Identity (Odbas.Bits.not : Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem constant :
    ¬ ∀ (n : ℕ) [NeZero n], Unary.Constant (Odbas.Bits.not : Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem involutive :
    ∀ (n : ℕ) [NeZero n], Unary.Involutive (Odbas.Bits.not : Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem idempotent :
    ¬ ∀ (n : ℕ) [NeZero n], Unary.Idempotent (Odbas.Bits.not : Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem unipotent :
    ¬ ∀ (n : ℕ) [NeZero n], Unary.Unipotent (Odbas.Bits.not : Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem anti_identity :
    ∀ (n : ℕ) [NeZero n], Unary.AntiIdentity (Odbas.Bits.not : Odbas.Bits n → Odbas.Bits n) :=
  fun n _ a h => absurd (congrFun h 0) (by simp [Bits.not])

end unary.bits.not
