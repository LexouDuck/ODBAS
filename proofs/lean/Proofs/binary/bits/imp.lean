import Odbas
import Odbas.BitFacts
import Odbas.Bits
import Proofs.binary.bool.imp

/-! (𝔹ⁿ, ⇒) -/

namespace binary.bits.imp
open Odbas

theorem well_defined :
    ∀ (n : ℕ) [NeZero n], Binary.WellDefined (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem closed :
    ∀ (n : ℕ) [NeZero n], Binary.Closed (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); grind [Bits.each, Bits.not, Bits.le]

theorem unital :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Unital (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_unital :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightUnital (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Inversible (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftInversible (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightInversible (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem inverse_property :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.InverseProperty (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem uniquely_regular :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.UniquelyRegular (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_cancellative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftCancellative (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_cancellative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightCancellative (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem associative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Associative (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem flexible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Flexible (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_involutory :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftInvolutory (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem semisymmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Semisymmetric (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem commutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Commutative (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem centerless :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Centerless (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Anticommutative (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAnticommutative (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAnticommutative (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Absorbant (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAbsorbant (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem idempotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Idempotent (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem conservative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Conservative (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_regular :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftRegular (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem unipotent :
    ∀ (n : ℕ) [NeZero n], Binary.Unipotent (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem left_zeropotent :
    ∀ (n : ℕ) [NeZero n], Binary.LeftZeropotent (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem right_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightZeropotent (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftUnar (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightUnar (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZero (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightZero (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_autodistributive :
    ∀ (n : ℕ) [NeZero n], Binary.LeftAutodistributive (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem right_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAutodistributive (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem moufang :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Moufang (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_alternative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAlternative (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_alternative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAlternative (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_semimedial :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftSemimedial (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_semimedial :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightSemimedial (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem medial :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Medial (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem jordan_identity :
    ∀ (n : ℕ) [NeZero n], Binary.JordanIdentity (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => by
  (repeat intro); funext i; simp_all only [Bits.each, Bits.not, funext_iff]; grind

theorem central :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Central (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem left_divisible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftDivisible (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_divisible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightDivisible (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => absurd (h 2) (by decide)

theorem right_absorbant :
    ∀ (n : ℕ) [NeZero n], Binary.RightAbsorbant (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => ⟨Bits.all true, fun a => funext fun i => (show ∀ x, Odbas.Bool.imp x true = true by decide) (a i)⟩

theorem rigid :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Rigid (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => Bits.not_rigid _ (h 2)

theorem power_associative :
    ∀ (n : ℕ) [NeZero n], ¬ Binary.PowerAssociative (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => Part.powerAssociative (Bits.single _) binary.bool.imp.power_associative

theorem functionally_complete :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.FunctionallyComplete (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun h => Bits.not_complete _ (h 2)

theorem weakly_inversible :
    ∀ (n : ℕ) [NeZero n], Binary.WeaklyInversible (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => ⟨Bits.all true, .inl fun a => funext fun i => (show ∀ x, Odbas.Bool.imp true x = x by decide) (a i),
  fun a => ⟨a, funext fun i => (show ∀ x, Odbas.Bool.imp x x = true by decide) (a i), funext fun i => (show ∀ x, Odbas.Bool.imp x x = true by decide) (a i)⟩⟩

theorem regular :
    ∀ (n : ℕ) [NeZero n], Binary.Regular (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ a => ⟨Bits.all true, funext fun i => (show ∀ x, Odbas.Bool.imp (Odbas.Bool.imp x true) x = x by decide) (a i)⟩

theorem left_unital :
    ∀ (n : ℕ) [NeZero n], Binary.LeftUnital (Odbas.Bits.each Odbas.Bool.imp : Odbas.Bits n → Odbas.Bits n → Odbas.Bits n) :=
  fun n _ => ⟨Bits.all true, fun a => funext fun i => (show ∀ x, Odbas.Bool.imp true x = x by decide) (a i), fun g h => funext fun i => by
  have := congrFun (h (Bits.all false)) i; have k := congrFun (h (Bits.all true)) i; simp only [Bits.each, Bits.all] at this k; revert this k; generalize g i = y; show _ → _ → y = true; revert y; decide⟩

end binary.bits.imp
