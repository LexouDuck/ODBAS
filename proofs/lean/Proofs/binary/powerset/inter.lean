import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Odbas.Subsets
import Odbas.Symmetries

/-! (𝒫(X), ∩) -/

namespace binary.powerset.inter
open Odbas Odbas.Subsets
variable (X : Type)
set_option linter.unusedSectionVars false

theorem well_defined : Binary.WellDefined ((· ∩ ·) : Set X → Set X → Set X) :=
  by rintro a b c d rfl rfl; rfl

theorem closed : Binary.Closed ((· ∩ ·) : Set X → Set X → Set X) := fun _ _ => ⟨_, rfl⟩

theorem unital : Binary.Unital ((· ∩ ·) : Set X → Set X → Set X) :=
  ⟨Set.univ, by simp, fun e h => by simpa using h Set.univ⟩

theorem left_unital : Binary.LeftUnital ((· ∩ ·) : Set X → Set X → Set X) :=
  ⟨Set.univ, by simp, fun e h => by simpa using h Set.univ⟩

theorem right_unital : Binary.RightUnital ((· ∩ ·) : Set X → Set X → Set X) :=
  ⟨Set.univ, by simp, fun e h => by simpa using h Set.univ⟩

theorem inversible : ¬ ∀ (X : Type), Binary.Inversible ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_inversible :
    ¬ ∀ (X : Type), Binary.LeftInversible ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_inversible :
    ¬ ∀ (X : Type), Binary.RightInversible ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem weakly_inversible :
    ¬ ∀ (X : Type), Binary.WeaklyInversible ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem regular : Binary.Regular ((· ∩ ·) : Set X → Set X → Set X) := fun a => ⟨a, by simp⟩

theorem uniquely_regular : Binary.UniquelyRegular ((· ∩ ·) : Set X → Set X → Set X) :=
  fun a => ⟨a, by simp, fun y h => by simp at h; grind⟩

theorem left_cancellative :
    ¬ ∀ (X : Type), Binary.LeftCancellative ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_cancellative :
    ¬ ∀ (X : Type), Binary.RightCancellative ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem associative : Binary.Associative ((· ∩ ·) : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp; tauto

theorem flexible : Binary.Flexible ((· ∩ ·) : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp; tauto

theorem commutative : Binary.Commutative ((· ∩ ·) : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp; tauto

theorem centerless : ¬ ∀ (X : Type), Binary.Centerless ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem anticommutative :
    ¬ ∀ (X : Type), Binary.Anticommutative ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_anticommutative :
    ¬ ∀ (X : Type), Binary.LeftAnticommutative ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_anticommutative :
    ¬ ∀ (X : Type), Binary.RightAnticommutative ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem absorbant : Binary.Absorbant ((· ∩ ·) : Set X → Set X → Set X) := ⟨∅, by simp⟩

theorem left_absorbant : Binary.LeftAbsorbant ((· ∩ ·) : Set X → Set X → Set X) := ⟨∅, by simp⟩

theorem right_absorbant : Binary.RightAbsorbant ((· ∩ ·) : Set X → Set X → Set X) := ⟨∅, by simp⟩

theorem idempotent : Binary.Idempotent ((· ∩ ·) : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp

theorem conservative : ¬ ∀ (X : Type), Binary.Conservative ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem unipotent : ¬ ∀ (X : Type), Binary.Unipotent ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_zeropotent :
    ¬ ∀ (X : Type), Binary.LeftZeropotent ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_zeropotent :
    ¬ ∀ (X : Type), Binary.RightZeropotent ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_unar : ¬ ∀ (X : Type), Binary.LeftUnar ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_unar : ¬ ∀ (X : Type), Binary.RightUnar ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_zero : ¬ ∀ (X : Type), Binary.LeftZero ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_zero : ¬ ∀ (X : Type), Binary.RightZero ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_autodistributive : Binary.LeftAutodistributive ((· ∩ ·) : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp; tauto

theorem right_autodistributive : Binary.RightAutodistributive ((· ∩ ·) : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp; tauto

theorem moufang : Binary.Moufang ((· ∩ ·) : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp; tauto

theorem left_alternative : Binary.LeftAlternative ((· ∩ ·) : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp

theorem right_alternative : Binary.RightAlternative ((· ∩ ·) : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp

theorem left_semimedial : Binary.LeftSemimedial ((· ∩ ·) : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp; tauto

theorem right_semimedial : Binary.RightSemimedial ((· ∩ ·) : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp; tauto

theorem medial : Binary.Medial ((· ∩ ·) : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp; tauto

theorem jordan_identity : Binary.JordanIdentity ((· ∩ ·) : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp; tauto

theorem central : ¬ ∀ (X : Type), Binary.Central ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_divisible : ¬ ∀ (X : Type), Binary.LeftDivisible ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_divisible :
    ¬ ∀ (X : Type), Binary.RightDivisible ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem rigid : ¬ ∀ (X : Type), Binary.Rigid ((· ∩ ·) : Set X → Set X → Set X) :=
  fun h => Symmetries.parts (· ∧ ·) (fun _ _ _ => Iff.rfl) (h Bool)

end binary.powerset.inter
