import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (𝔽ₚ, ≠) -/

namespace endorelation.fp.ne
open Odbas

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
private theorem pair : (0 : ZMod 2) ≠ 1 := by decide
private theorem two : ∀ x : ZMod 2, x = (0 : ZMod 2) ∨ x = 1 := by decide
private instance : Relations.Three (ZMod 3) := ⟨⟨0, 1, 2, by decide⟩⟩

theorem universal :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Universal ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_universal

theorem empty :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Empty ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_empty

theorem identity :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Identity ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiIdentity ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Reflexive ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiReflexive ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.anti_reflexive

theorem coreflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Coreflexive ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiCoreflexive ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Symmetric ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.symmetric

theorem asymmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Asymmetric ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiSymmetric ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiAsymmetric ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.anti_asymmetric

theorem transitive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Transitive ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_transitive

theorem anti_transitive :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiTransitive ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun h => Relations.Ne.not_anti_transitive (S := ZMod 3) (h 3)

theorem cotransitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Cotransitive ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.QuasiTransitive ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.TransitivityOfIncomparability ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.WellFounded ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_well_founded

theorem left_total :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LeftTotal ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.left_total

theorem right_total :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.RightTotal ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.right_total

theorem left_unique :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.LeftUnique ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun h => Relations.Ne.not_left_unique (S := ZMod 3) (h 3)

theorem right_unique :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.RightUnique ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun h => Relations.Ne.not_right_unique (S := ZMod 3) (h 3)

theorem left_euclidean :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LeftEuclidean ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.RightEuclidean ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_right_euclidean

theorem downward_directed :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.DownwardDirected ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun h => Relations.Ne.not_downward_directed_of_two pair two (h 2)

theorem upward_directed :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.UpwardDirected ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun h => Relations.Ne.not_upward_directed_of_two pair two (h 2)

theorem difunctional :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.Difunctional ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun h => Relations.Ne.not_difunctional (S := ZMod 3) (h 3)

theorem dense :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.Dense ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun h => Relations.Ne.not_dense_of_two pair two (h 2)

theorem complete :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Complete ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.complete

theorem comparable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Comparable ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_comparable

theorem incomparable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Incomparable ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_incomparable

theorem trichotomous :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Trichotomous ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_trichotomous

theorem ferrers :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Ferrers ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_ferrers

theorem semitransitive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Semitransitive ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_has_increasing_pair

theorem has_least :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasLeast ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasGreatest ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Ne.not_subsets_have_least

theorem set_like :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.SetLike ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Endorelation.setLike _

theorem many_to_many :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.ManyToMany ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun h => Relations.Ne.not_many_to_many_of_two two (h 2)

theorem locally_finite :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LocallyFinite ((· ≠ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Between.finite

end endorelation.fp.ne
