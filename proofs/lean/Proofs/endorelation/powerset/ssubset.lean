import Mathlib.Tactic.Tauto
import Odbas.Between
import Odbas.Moves
import Odbas.NearMisses
import Odbas.RelationMoves
import Odbas.Subsets

/-! (𝒫(X), ⊂) -/

namespace endorelation.powerset.ssubset
open Odbas Odbas.Subsets
variable (X : Type)
set_option linter.unusedSectionVars false

theorem universal :
    ¬ ∀ (X : Type), Endorelation.Universal ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem empty : ¬ ∀ (X : Type), Endorelation.Empty ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem identity : ¬ ∀ (X : Type), Endorelation.Identity ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem anti_identity :
    ¬ ∀ (X : Type), Endorelation.AntiIdentity ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem reflexive :
    ¬ ∀ (X : Type), Endorelation.Reflexive ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem anti_reflexive : Endorelation.AntiReflexive ((· ⊂ ·) : Set X → Set X → Prop) :=
  by (repeat intro); grind

theorem coreflexive :
    ¬ ∀ (X : Type), Endorelation.Coreflexive ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem anti_coreflexive : Endorelation.AntiCoreflexive ((· ⊂ ·) : Set X → Set X → Prop) :=
  by (repeat intro); grind

theorem left_quasi_reflexive :
    ¬ ∀ (X : Type), Endorelation.LeftQuasiReflexive ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_quasi_reflexive :
    ¬ ∀ (X : Type), Endorelation.RightQuasiReflexive ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem symmetric :
    ¬ ∀ (X : Type), Endorelation.Symmetric ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem asymmetric : Endorelation.Asymmetric ((· ⊂ ·) : Set X → Set X → Prop) :=
  by (repeat intro); grind

theorem anti_symmetric : Endorelation.AntiSymmetric ((· ⊂ ·) : Set X → Set X → Prop) :=
  by (repeat intro); grind

theorem anti_asymmetric : Endorelation.AntiAsymmetric ((· ⊂ ·) : Set X → Set X → Prop) :=
  by (repeat intro); grind

theorem transitive : Endorelation.Transitive ((· ⊂ ·) : Set X → Set X → Prop) :=
  by (repeat intro); grind

theorem anti_transitive :
    ¬ ∀ (X : Type), Endorelation.AntiTransitive ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem cotransitive :
    ¬ ∀ (X : Type), Endorelation.Cotransitive ((· ⊂ ·) : Set X → Set X → Prop) := fun h =>
  absurd (h (Fin 4) {0} {2} {0, 1}) (by simp [Set.ssubset_def, Set.subset_def])

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ⊂ ·) : Set X → Set X → Prop) :=
  by (repeat intro); grind

theorem transitivity_of_incomparability :
    ¬ ∀ (X : Type), Endorelation.TransitivityOfIncomparability ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h =>
    absurd (h (Fin 4) {0} {2} {0, 1}) (by simp [Set.ssubset_def, Set.subset_def])

theorem well_founded :
    ¬ ∀ (X : Type), Endorelation.WellFounded ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => by
    -- {0, 1, 2…} ⊃ {1, 2…} ⊃ {2…} … never ends
    obtain ⟨m, ⟨n, rfl⟩, g⟩ := h ℕ (fun s => ∃ n, {k | n ≤ k} = s) ⟨_, 0, rfl⟩
    refine g _ ⟨n + 1, rfl⟩ ⟨fun k (h : n + 1 ≤ k) => (by omega : n ≤ k), fun s => ?_⟩
    have : n + 1 ≤ n := s (le_refl n); omega

theorem left_total :
    ¬ ∀ (X : Type), Endorelation.LeftTotal ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_total_except :
    ∀ (X : Type), Endorelation.Except.LeftTotal ((· ⊂ ·) : Set X → Set X → Prop) Set.univ :=
  fun X a h => ⟨Set.univ, Set.ssubset_univ_iff.mpr h⟩

theorem right_total :
    ¬ ∀ (X : Type), Endorelation.RightTotal ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_total_except :
    ∀ (X : Type), Endorelation.Except.RightTotal ((· ⊂ ·) : Set X → Set X → Prop) ∅ :=
  fun X a h => ⟨∅, Set.empty_ssubset.mpr (Set.nonempty_iff_ne_empty.mpr h)⟩

theorem left_unique :
    ¬ ∀ (X : Type), Endorelation.LeftUnique ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_unique :
    ¬ ∀ (X : Type), Endorelation.RightUnique ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_euclidean :
    ¬ ∀ (X : Type), Endorelation.LeftEuclidean ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_euclidean :
    ¬ ∀ (X : Type), Endorelation.RightEuclidean ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem difunctional :
    ¬ ∀ (X : Type), Endorelation.Difunctional ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem downward_directed :
    ¬ ∀ (X : Type), Endorelation.DownwardDirected ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem downward_directed_except :
    ∀ (X : Type), Endorelation.Except.DownwardDirected ((· ⊂ ·) : Set X → Set X → Prop) ∅ :=
  fun X a b h k =>
  ⟨∅, Set.empty_ssubset.mpr (Set.nonempty_iff_ne_empty.mpr h),
    Set.empty_ssubset.mpr (Set.nonempty_iff_ne_empty.mpr k)⟩

theorem upward_directed :
    ¬ ∀ (X : Type), Endorelation.UpwardDirected ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem upward_directed_except :
    ∀ (X : Type), Endorelation.Except.UpwardDirected ((· ⊂ ·) : Set X → Set X → Prop) Set.univ :=
  fun X a b h k =>
  ⟨Set.univ, Set.ssubset_univ_iff.mpr h, Set.ssubset_univ_iff.mpr k⟩

theorem dense : ¬ ∀ (X : Type), Endorelation.Dense ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem complete : ¬ ∀ (X : Type), Endorelation.Complete ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem comparable :
    ¬ ∀ (X : Type), Endorelation.Comparable ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem incomparable :
    ¬ ∀ (X : Type), Endorelation.Incomparable ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem trichotomous :
    ¬ ∀ (X : Type), Endorelation.Trichotomous ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => by
    simpa [of_inj, of_ssubset] using h Bool (of true false) (of false true)

theorem compatible :
    ¬ ∀ (X : Type), Endorelation.Compatible ((· ⊂ ·) : Set X → Set X → Prop) := fun h =>
  absurd (h Bool 1 (fun x => (x 0)ᶜ) (fun _ => ∅) (fun _ => Set.univ) (by simp)) (by simp [Set.ssubset_def])

theorem set_like : Endorelation.SetLike ((· ⊂ ·) : Set X → Set X → Prop) :=
  by (repeat intro); tauto

theorem ferrers : ¬ ∀ (X : Type), Endorelation.Ferrers ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h =>
    absurd (h (Fin 4) {0} {0, 1} {2} {1, 2}) (by simp [Set.ssubset_def, Set.subset_def])

theorem semitransitive :
    ¬ ∀ (X : Type), Endorelation.Semitransitive ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h =>
    absurd (h (Fin 4) {0} {0, 1} {0, 1, 2} {3}) (by simp [Set.ssubset_def, Set.subset_def])

theorem has_increasing_pair :
    ¬ ∀ (X : Type), Endorelation.HasIncreasingPair ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => by
    obtain ⟨_, _, _, s⟩ := h Bool fun _ => ∅; exact ssubset_irrefl _ s

theorem has_least :
    ¬ ∀ (X : Type), Endorelation.HasLeast ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem has_least_except :
    ∀ (X : Type), Endorelation.Except.HasLeast ((· ⊂ ·) : Set X → Set X → Prop) ∅ := fun X =>
  ⟨∅, fun a h => Set.empty_ssubset.mpr (Set.nonempty_iff_ne_empty.mpr h)⟩

theorem has_greatest :
    ¬ ∀ (X : Type), Endorelation.HasGreatest ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem has_greatest_except :
    ∀ (X : Type), Endorelation.Except.HasGreatest ((· ⊂ ·) : Set X → Set X → Prop) Set.univ :=
  fun X =>
  ⟨Set.univ, fun a h => Set.ssubset_univ_iff.mpr h⟩

theorem subsets_have_least :
    ¬ ∀ (X : Type), Endorelation.SubsetsHaveLeast ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => by
    obtain ⟨m, _, g⟩ := h Bool (fun _ => True) ⟨∅, trivial⟩; exact ssubset_irrefl m (g m trivial)

theorem locally_finite : ¬ ∀ (X : Type), Endorelation.LocallyFinite ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => Between.infinite (S := Set ℕ) ∅ Set.univ (fun n : ℕ => {n}) Set.singleton_injective (fun n =>
    ⟨Set.empty_ssubset_singleton, (Set.ssubset_univ_iff.mpr (Set.ne_univ_iff_exists_notMem _ |>.mpr ⟨n + 1, by simp⟩))⟩) (h ℕ)

theorem homogeneous : ¬ ∀ (X : Type), Endorelation.Homogeneous ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => Moves.not_of_last (S := Set Unit) (a := ∅) (b := Set.univ) (c := Set.univ)
    ⟨Set.empty_subset _, fun h => h (Set.mem_univ ())⟩ (fun x h => h.2 (Set.subset_univ x)) (h Unit)

theorem rigid : ¬ ∀ (X : Type), Endorelation.Rigid ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => (RelationMoves.parts.proper (W := (· ⊂ ·)) fun _ _ => Iff.rfl).not_rigid (h Bool)

theorem confluent : ∀ (X : Type), Endorelation.Confluent ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun X => RelationMoves.toward (z := Set.univ) fun a => by
    rcases eq_or_ne a Set.univ with e | n
    · exact .inl e
    · exact .inr (Set.ssubset_univ_iff.mpr n)

theorem conversely_well_founded :
    ¬ ∀ (X : Type), Endorelation.ConverselyWellFounded ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => by
    obtain ⟨m, ⟨n, rfl⟩, l⟩ := h ℕ (fun s => ∃ n, s = Set.Iio n) ⟨_, 0, rfl⟩
    exact l _ ⟨n + 1, rfl⟩ (Set.Iio_ssubset_Iio (Nat.lt_succ_self n))

theorem circular : ¬ ∀ (X : Type), Endorelation.Circular ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => by
    have a : (∅ : Set Bool) ⊂ {true} := Set.empty_ssubset_singleton
    have b : ({true} : Set Bool) ⊂ Set.univ := Set.ssubset_univ_iff.mpr fun e => by have := Set.ext_iff.mp e false; simp at this
    exact (h Bool ∅ {true} Set.univ a b).2 (Set.empty_subset _)

theorem many_to_many : ¬ ∀ (X : Type), Endorelation.ManyToMany ((· ⊂ ·) : Set X → Set X → Prop) :=
  fun h => (h Empty).1 fun a _ c _ _ => Subsingleton.elim a c

end endorelation.powerset.ssubset
