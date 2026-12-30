import Mathlib.Tactic.Tauto
import Odbas.Subsets

/-! (𝒫(X), ∪) -/

namespace pair.powerset.union_inter
open Odbas Odbas.Subsets
variable (X : Type)
set_option linter.unusedSectionVars false

theorem left_distributive :
    Pair.LeftDistributive ((· ∪ ·) : Set X → Set X → Set X) (· ∩ ·) :=
  by (repeat intro); ext; simp; tauto

theorem right_distributive :
    Pair.RightDistributive ((· ∪ ·) : Set X → Set X → Set X) (· ∩ ·) :=
  by (repeat intro); ext; simp; tauto

theorem absorptive : Pair.Absorptive ((· ∪ ·) : Set X → Set X → Set X) (· ∩ ·) :=
  by (repeat intro); simp

theorem modular : Pair.Modular ((· ∪ ·) : Set X → Set X → Set X) (· ∩ ·) :=
  by (repeat intro); ext; simp; tauto

theorem annihilating : Pair.Annihilating ((· ∪ ·) : Set X → Set X → Set X) (· ∩ ·) :=
  ⟨∅, by simp⟩

theorem anticommutative :
    ¬ ∀ (X : Type), Pair.Anticommutative ((· ∪ ·) : Set X → Set X → Set X) (· ∩ ·) :=
  fun h => absurd (h Bool) (by subsets)

theorem non_zero_inversible :
    ¬ ∀ (X : Type), Pair.NonZeroInversible ((· ∪ ·) : Set X → Set X → Set X) (· ∩ ·) :=
  fun h => absurd (h Bool) (by subsets)

theorem non_trivial :
    ¬ ∀ (X : Type), Pair.NonTrivial ((· ∪ ·) : Set X → Set X → Set X) (· ∩ ·) :=
  fun h => by
    -- there is only one subset of ∅
    obtain ⟨_, _, _, _, n⟩ := h Empty; exact n (Subsingleton.elim _ _)

theorem no_zero_divisors :
    ¬ ∀ (X : Type), Pair.NoZeroDivisors ((· ∪ ·) : Set X → Set X → Set X) (· ∩ ·) :=
  fun h => absurd (h Bool) (by subsets)

theorem complemented : Pair.Complemented ((· ∪ ·) : Set X → Set X → Set X) (· ∩ ·) :=
  ⟨∅, Set.univ, fun a => ⟨by simp, by simp⟩, fun a => ⟨by simp, by simp⟩, fun a =>
    ⟨aᶜ, Set.union_compl_self a, Set.inter_compl_self a⟩⟩

end pair.powerset.union_inter
