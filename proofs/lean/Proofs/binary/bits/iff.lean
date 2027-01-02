import Odbas
import Odbas.BitFacts
import Odbas.Bits

/-! (𝔹ⁿ, ⇔) -/

namespace binary.bits.iff
open Odbas

theorem well_defined :
    ∀ (n : ℕ) [NeZero n], Binary.WellDefined (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem closed :
    ∀ (n : ℕ) [NeZero n], Binary.Closed (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem associative :
    ∀ (n : ℕ) [NeZero n], Binary.Associative (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem flexible :
    ∀ (n : ℕ) [NeZero n], Binary.Flexible (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem left_involutory :
    ∀ (n : ℕ) [NeZero n], Binary.LeftInvolutory (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem semisymmetric :
    ∀ (n : ℕ) [NeZero n], Binary.Semisymmetric (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem commutative :
    ∀ (n : ℕ) [NeZero n], Binary.Commutative (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem centerless :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Centerless (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Absorbant (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAbsorbant (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAbsorbant (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem idempotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Idempotent (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem conservative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Conservative (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_regular :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftRegular (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem unipotent :
    ∀ (n : ℕ) [NeZero n], Binary.Unipotent (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem left_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZeropotent (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightZeropotent (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftUnar (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightUnar (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZero (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightZero (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAutodistributive (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAutodistributive (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem diassociative :
    ∀ (n : ℕ) [NeZero n], Binary.Diassociative (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem moufang :
    ∀ (n : ℕ) [NeZero n], Binary.Moufang (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem left_alternative :
    ∀ (n : ℕ) [NeZero n], Binary.LeftAlternative (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem right_alternative :
    ∀ (n : ℕ) [NeZero n], Binary.RightAlternative (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem jordan_identity :
    ∀ (n : ℕ) [NeZero n], Binary.JordanIdentity (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem central :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Central (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem unital :
    ∀ (n : ℕ) [NeZero n], Binary.Unital (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => Halves.unital Bits.iff

theorem torsion_free :
    ∀ (n : ℕ) [NeZero n], ¬ Binary.TorsionFree (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => Halves.not_torsionFree Bits.iff Bits.ne

theorem rigid :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Rigid (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => Bits.not_rigid _ (h 2)

theorem functionally_complete :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.FunctionallyComplete (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => Bits.not_complete _ (h 2)

theorem inversible :
    ∀ (n : ℕ) [NeZero n], Binary.Inversible (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => Halves.inversible Bits.iff

theorem anticommutative :
    ∀ (n : ℕ) [NeZero n], Binary.Anticommutative (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => Halves.anticommutative Bits.iff

theorem left_anticommutative :
    ∀ (n : ℕ) [NeZero n], Binary.LeftAnticommutative (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => Halves.leftAnticommutative Bits.iff

theorem right_anticommutative :
    ∀ (n : ℕ) [NeZero n], Binary.RightAnticommutative (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => Halves.rightAnticommutative Bits.iff

theorem periodic :
    ∀ (n : ℕ) [NeZero n], Binary.Periodic (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => Halves.periodic Bits.iff

theorem solvable :
    ∀ (n : ℕ) [NeZero n], Binary.Solvable (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => Halves.solvable Bits.iff

theorem simple :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Simple (Odbas.Bits.each Odbas.Bool.iff : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => Halves.not_simple Bits.iff (a := Bits.all false) (b := fun i => i = 0) (by decide) (by decide) (by decide) (h 2)

end binary.bits.iff
