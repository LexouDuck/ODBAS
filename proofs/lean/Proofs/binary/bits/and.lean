import Odbas
import Odbas.BitFacts
import Odbas.Bits

/-! (𝔹ⁿ, ∧) -/

namespace binary.bits.and
open Odbas

theorem well_defined :
    ∀ (n : ℕ) [NeZero n], Binary.WellDefined (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem closed :
    ∀ (n : ℕ) [NeZero n], Binary.Closed (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Inversible (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftInversible (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightInversible (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem weakly_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.WeaklyInversible (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem inverse_property :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.InverseProperty (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_cancellative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftCancellative (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_cancellative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightCancellative (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem associative :
    ∀ (n : ℕ) [NeZero n], Binary.Associative (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem flexible :
    ∀ (n : ℕ) [NeZero n], Binary.Flexible (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem left_involutory :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftInvolutory (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem semisymmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Semisymmetric (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem commutative :
    ∀ (n : ℕ) [NeZero n], Binary.Commutative (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem centerless :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Centerless (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Anticommutative (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAnticommutative (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAnticommutative (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem idempotent :
    ∀ (n : ℕ) [NeZero n], Binary.Idempotent (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem conservative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Conservative (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_regular :
    ∀ (n : ℕ) [NeZero n], Binary.LeftRegular (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem unipotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Unipotent (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZeropotent (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightZeropotent (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftUnar (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightUnar (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZero (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightZero (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_autodistributive :
    ∀ (n : ℕ) [NeZero n], Binary.LeftAutodistributive (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem right_autodistributive :
    ∀ (n : ℕ) [NeZero n], Binary.RightAutodistributive (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem diassociative :
    ∀ (n : ℕ) [NeZero n], Binary.Diassociative (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem moufang :
    ∀ (n : ℕ) [NeZero n], Binary.Moufang (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem left_alternative :
    ∀ (n : ℕ) [NeZero n], Binary.LeftAlternative (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem right_alternative :
    ∀ (n : ℕ) [NeZero n], Binary.RightAlternative (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem left_semimedial :
    ∀ (n : ℕ) [NeZero n], Binary.LeftSemimedial (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem right_semimedial :
    ∀ (n : ℕ) [NeZero n], Binary.RightSemimedial (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem medial :
    ∀ (n : ℕ) [NeZero n], Binary.Medial (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem jordan_identity :
    ∀ (n : ℕ) [NeZero n], Binary.JordanIdentity (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem central :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Central (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_divisible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftDivisible (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_divisible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightDivisible (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem unital :
    ∀ (n : ℕ) [NeZero n], Binary.Unital (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => Bounded.unital Bits.and

theorem absorbant :
    ∀ (n : ℕ) [NeZero n], Binary.Absorbant (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => Bounded.absorbant Bits.and

theorem rigid :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Rigid (Odbas.Bits.each Bool.and : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => Bits.not_rigid _ (h 2)

end binary.bits.and
