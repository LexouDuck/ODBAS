import Mathlib.Tactic.Tauto
import Odbas.Subsets

/-! (𝒫(X), ▵) -/

namespace binary.powerset.symm_diff
open Odbas Odbas.Subsets
variable (X : Type)
set_option linter.unusedSectionVars false

theorem well_defined : Binary.WellDefined (symmDiff : Set X → Set X → Set X) :=
  by rintro a b c d rfl rfl; rfl

theorem closed : Binary.Closed (symmDiff : Set X → Set X → Set X) := fun _ _ => ⟨_, rfl⟩

theorem unital : Binary.Unital (symmDiff : Set X → Set X → Set X) :=
  ⟨∅, by simp, fun e h => by simpa using h ∅⟩

theorem left_unital : Binary.LeftUnital (symmDiff : Set X → Set X → Set X) :=
  ⟨∅, by simp, fun e h => by simpa using h ∅⟩

theorem right_unital : Binary.RightUnital (symmDiff : Set X → Set X → Set X) :=
  ⟨∅, by simp, fun e h => by simpa using h ∅⟩

theorem inversible : Binary.Inversible (symmDiff : Set X → Set X → Set X) :=
  ⟨∅, fun a => ⟨by simp, by simp⟩, fun a => ⟨a, by simp⟩⟩

theorem left_inversible : Binary.LeftInversible (symmDiff : Set X → Set X → Set X) :=
  ⟨∅, fun a => ⟨by simp, by simp⟩, fun a => ⟨a, by simp⟩⟩

theorem right_inversible : Binary.RightInversible (symmDiff : Set X → Set X → Set X) :=
  ⟨∅, fun a => ⟨by simp, by simp⟩, fun a => ⟨a, by simp⟩⟩

theorem weakly_inversible : Binary.WeaklyInversible (symmDiff : Set X → Set X → Set X) :=
  ⟨∅, by simp⟩

theorem regular : Binary.Regular (symmDiff : Set X → Set X → Set X) := by (repeat intro); simp

theorem uniquely_regular : Binary.UniquelyRegular (symmDiff : Set X → Set X → Set X) :=
  fun a => ⟨a, by simp⟩

theorem left_cancellative : Binary.LeftCancellative (symmDiff : Set X → Set X → Set X) :=
  fun a b c h => by simpa using h

theorem right_cancellative : Binary.RightCancellative (symmDiff : Set X → Set X → Set X) :=
  fun a b c h => by simpa using h

theorem associative : Binary.Associative (symmDiff : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp only [Set.mem_symmDiff]; tauto

theorem flexible : Binary.Flexible (symmDiff : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp only [Set.mem_symmDiff]; tauto

theorem commutative : Binary.Commutative (symmDiff : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp only [Set.mem_symmDiff]; tauto

theorem centerless : ¬ ∀ (X : Type), Binary.Centerless (symmDiff : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem absorbant : ¬ ∀ (X : Type), Binary.Absorbant (symmDiff : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_absorbant :
    ¬ ∀ (X : Type), Binary.LeftAbsorbant (symmDiff : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_absorbant :
    ¬ ∀ (X : Type), Binary.RightAbsorbant (symmDiff : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem idempotent : ¬ ∀ (X : Type), Binary.Idempotent (symmDiff : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem conservative : ¬ ∀ (X : Type), Binary.Conservative (symmDiff : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem unipotent : Binary.Unipotent (symmDiff : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp

theorem left_zeropotent :
    ¬ ∀ (X : Type), Binary.LeftZeropotent (symmDiff : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_zeropotent :
    ¬ ∀ (X : Type), Binary.RightZeropotent (symmDiff : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_unar : ¬ ∀ (X : Type), Binary.LeftUnar (symmDiff : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_unar : ¬ ∀ (X : Type), Binary.RightUnar (symmDiff : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_zero : ¬ ∀ (X : Type), Binary.LeftZero (symmDiff : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_zero : ¬ ∀ (X : Type), Binary.RightZero (symmDiff : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_autodistributive :
    ¬ ∀ (X : Type), Binary.LeftAutodistributive (symmDiff : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_autodistributive :
    ¬ ∀ (X : Type), Binary.RightAutodistributive (symmDiff : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem moufang : Binary.Moufang (symmDiff : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp only [Set.mem_symmDiff]; tauto

theorem left_alternative : Binary.LeftAlternative (symmDiff : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp only [Set.mem_symmDiff]; tauto

theorem right_alternative : Binary.RightAlternative (symmDiff : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp only [Set.mem_symmDiff]; tauto

theorem left_semimedial : Binary.LeftSemimedial (symmDiff : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp only [Set.mem_symmDiff]; tauto

theorem right_semimedial : Binary.RightSemimedial (symmDiff : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp only [Set.mem_symmDiff]; tauto

theorem medial : Binary.Medial (symmDiff : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp only [Set.mem_symmDiff]; tauto

theorem jordan_identity : Binary.JordanIdentity (symmDiff : Set X → Set X → Set X) :=
  by (repeat intro); ext; simp only [Set.mem_symmDiff]; tauto

theorem central : ¬ ∀ (X : Type), Binary.Central (symmDiff : Set X → Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

end binary.powerset.symm_diff
