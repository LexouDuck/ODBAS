import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Odbas.Subsets
import Odbas.Symmetries

/-! (𝒫(X), ∖) -/

namespace binary.powerset.diff
open Odbas Odbas.Subsets
variable (X : Type)
set_option linter.unusedSectionVars false

theorem well_defined : Binary.WellDefined ((· \ ·) : Set X → Set X → Set X) :=
  by rintro a b c d rfl rfl; rfl

theorem closed : Binary.Closed ((· \ ·) : Set X → Set X → Set X) := fun _ _ => ⟨_, rfl⟩

theorem unital : ¬ ∀ (X : Type), Binary.Unital ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_unital : ¬ ∀ (X : Type), Binary.LeftUnital ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_unital : Binary.RightUnital ((· \ ·) : Set X → Set X → Set X) :=
  ⟨∅, fun a => Set.sdiff_empty, fun e h => by
    ext x
    have := Set.ext_iff.mp (h Set.univ) x; simpa using this⟩

theorem inversible : ¬ ∀ (X : Type), Binary.Inversible ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_inversible :
    ¬ ∀ (X : Type), Binary.LeftInversible ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_inversible :
    ¬ ∀ (X : Type), Binary.RightInversible ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem weakly_inversible : Binary.WeaklyInversible ((· \ ·) : Set X → Set X → Set X) :=
  ⟨∅, by simp, fun a => ⟨a, by simp⟩⟩

theorem regular : ¬ ∀ (X : Type), Binary.Regular ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem uniquely_regular :
    ¬ ∀ (X : Type), Binary.UniquelyRegular ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_cancellative :
    ¬ ∀ (X : Type), Binary.LeftCancellative ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_cancellative :
    ¬ ∀ (X : Type), Binary.RightCancellative ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem associative : ¬ ∀ (X : Type), Binary.Associative ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem flexible : ¬ ∀ (X : Type), Binary.Flexible ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem commutative : ¬ ∀ (X : Type), Binary.Commutative ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem centerless : ¬ ∀ (X : Type), Binary.Centerless ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem anticommutative :
    ¬ ∀ (X : Type), Binary.Anticommutative ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_anticommutative :
    ¬ ∀ (X : Type), Binary.LeftAnticommutative ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_anticommutative :
    ¬ ∀ (X : Type), Binary.RightAnticommutative ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem absorbant : ¬ ∀ (X : Type), Binary.Absorbant ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_absorbant : Binary.LeftAbsorbant ((· \ ·) : Set X → Set X → Set X) := ⟨∅, by simp⟩

theorem right_absorbant :
    ¬ ∀ (X : Type), Binary.RightAbsorbant ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem idempotent : ¬ ∀ (X : Type), Binary.Idempotent ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem conservative : ¬ ∀ (X : Type), Binary.Conservative ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem unipotent : Binary.Unipotent ((· \ ·) : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp

theorem left_zeropotent :
    ¬ ∀ (X : Type), Binary.LeftZeropotent ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_zeropotent : Binary.RightZeropotent ((· \ ·) : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp

theorem left_unar : ¬ ∀ (X : Type), Binary.LeftUnar ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_unar : ¬ ∀ (X : Type), Binary.RightUnar ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_zero : ¬ ∀ (X : Type), Binary.LeftZero ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_zero : ¬ ∀ (X : Type), Binary.RightZero ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_autodistributive :
    ¬ ∀ (X : Type), Binary.LeftAutodistributive ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_autodistributive : Binary.RightAutodistributive ((· \ ·) : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp; tauto

theorem power_associative :
    ¬ ∀ (X : Type), Binary.PowerAssociative ((· \ ·) : Set X → Set X → Set X) := fun h => by
  have := h Unit Set.univ 0 1
  simp [Binary.power, Set.ext_iff] at this

theorem moufang : ¬ ∀ (X : Type), Binary.Moufang ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_alternative :
    ¬ ∀ (X : Type), Binary.LeftAlternative ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_alternative :
    ¬ ∀ (X : Type), Binary.RightAlternative ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_semimedial :
    ¬ ∀ (X : Type), Binary.LeftSemimedial ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_semimedial :
    ¬ ∀ (X : Type), Binary.RightSemimedial ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem medial : ¬ ∀ (X : Type), Binary.Medial ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem jordan_identity : Binary.JordanIdentity ((· \ ·) : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp

theorem central : ¬ ∀ (X : Type), Binary.Central ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_divisible : ¬ ∀ (X : Type), Binary.LeftDivisible ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_divisible :
    ¬ ∀ (X : Type), Binary.RightDivisible ((· \ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem rigid : ¬ ∀ (X : Type), Binary.Rigid ((· \ ·) : Set X → Set X → Set X) :=
  fun h => Symmetries.parts (fun a b => a ∧ ¬ b) (fun _ _ _ => Iff.rfl) (h Bool)

end binary.powerset.diff
