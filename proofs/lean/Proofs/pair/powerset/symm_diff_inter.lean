import Mathlib.Tactic.Tauto
import Odbas.Subsets

/-! (𝒫(X), ▵) -/

namespace pair.powerset.symm_diff_inter
open Odbas Odbas.Subsets
variable (X : Type)
set_option linter.unusedSectionVars false

theorem left_distributive :
    Pair.LeftDistributive (symmDiff : Set X → Set X → Set X) (· ∩ ·) :=
  by (repeat intro); ext; simp only [Set.mem_symmDiff, Set.mem_inter_iff]; tauto

theorem right_distributive :
    Pair.RightDistributive (symmDiff : Set X → Set X → Set X) (· ∩ ·) :=
  by (repeat intro); ext; simp only [Set.mem_symmDiff, Set.mem_inter_iff]; tauto

theorem absorptive :
    ¬ ∀ (X : Type), Pair.Absorptive (symmDiff : Set X → Set X → Set X) (· ∩ ·) :=
  fun h => absurd (h Bool) (by subsets)

theorem modular : Pair.Modular (symmDiff : Set X → Set X → Set X) (· ∩ ·) :=
  by (repeat intro); ext; simp only [Set.mem_symmDiff, Set.mem_inter_iff]; tauto

theorem annihilating : Pair.Annihilating (symmDiff : Set X → Set X → Set X) (· ∩ ·) :=
  ⟨∅, by simp⟩

theorem anticommutative : Pair.Anticommutative (symmDiff : Set X → Set X → Set X) (· ∩ ·) :=
  ⟨∅, fun a => ⟨by simp, by simp⟩, fun a b => by
    simp [Set.inter_comm b]⟩

theorem non_zero_inversible :
    ¬ ∀ (X : Type), Pair.NonZeroInversible (symmDiff : Set X → Set X → Set X) (· ∩ ·) :=
  fun h => absurd (h Bool) (by subsets)

theorem non_trivial :
    ¬ ∀ (X : Type), Pair.NonTrivial (symmDiff : Set X → Set X → Set X) (· ∩ ·) :=
  fun h => by
    -- there is only one subset of ∅
    obtain ⟨_, _, _, _, n⟩ := h Empty; exact n (Subsingleton.elim _ _)

theorem no_zero_divisors :
    ¬ ∀ (X : Type), Pair.NoZeroDivisors (symmDiff : Set X → Set X → Set X) (· ∩ ·) :=
  fun h => absurd (h Bool) (by subsets)

theorem complemented : Pair.Complemented (symmDiff : Set X → Set X → Set X) (· ∩ ·) :=
  ⟨∅, Set.univ, fun a => ⟨by simp, by simp⟩, fun a => ⟨by simp, by simp⟩, fun a =>
    ⟨aᶜ, by ext; simp [Set.mem_symmDiff], Set.inter_compl_self a⟩⟩

end pair.powerset.symm_diff_inter
