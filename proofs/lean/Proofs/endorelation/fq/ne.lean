import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (𝔽_q, ≠) -/

namespace endorelation.fq.ne
open Odbas

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
private theorem pair : (0 : ZMod 2) ≠ 1 := by decide
private theorem two : ∀ x : ZMod 2, x = (0 : ZMod 2) ∨ x = 1 := by decide
private instance : Relations.Three (ZMod 3) := ⟨⟨0, 1, 2, by decide⟩⟩

theorem universal :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Universal ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_universal

theorem empty : ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Empty ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_empty

theorem identity :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Identity ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_identity

theorem anti_identity :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.AntiIdentity ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.anti_identity

theorem reflexive :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Reflexive ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.AntiReflexive ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.anti_reflexive

theorem coreflexive :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Coreflexive ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.AntiCoreflexive ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.Symmetric ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.symmetric

theorem asymmetric :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Asymmetric ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.AntiSymmetric ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.AntiAsymmetric ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.anti_asymmetric

theorem transitive :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Transitive ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_transitive

theorem anti_transitive :
    ¬ ∀ (F : Type) [Field F] [Finite F], Endorelation.AntiTransitive ((· ≠ ·) : F → F → Prop) :=
  fun h => Relations.Ne.not_anti_transitive (S := ZMod 3) (h (ZMod 3))

theorem cotransitive :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.Cotransitive ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.QuasiTransitive ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.TransitivityOfIncomparability ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.WellFounded ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_well_founded

theorem left_total :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.LeftTotal ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.left_total

theorem right_total :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.RightTotal ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.right_total

theorem left_unique :
    ¬ ∀ (F : Type) [Field F] [Finite F], Endorelation.LeftUnique ((· ≠ ·) : F → F → Prop) :=
  fun h => Relations.Ne.not_left_unique (S := ZMod 3) (h (ZMod 3))

theorem right_unique :
    ¬ ∀ (F : Type) [Field F] [Finite F], Endorelation.RightUnique ((· ≠ ·) : F → F → Prop) :=
  fun h => Relations.Ne.not_right_unique (S := ZMod 3) (h (ZMod 3))

theorem left_euclidean :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.LeftEuclidean ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.RightEuclidean ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_right_euclidean

theorem downward_directed :
    ¬ ∀ (F : Type) [Field F] [Finite F], Endorelation.DownwardDirected ((· ≠ ·) : F → F → Prop) :=
  fun h => Relations.Ne.not_downward_directed_of_two pair two (h (ZMod 2))

theorem upward_directed :
    ¬ ∀ (F : Type) [Field F] [Finite F], Endorelation.UpwardDirected ((· ≠ ·) : F → F → Prop) :=
  fun h => Relations.Ne.not_upward_directed_of_two pair two (h (ZMod 2))

theorem difunctional :
    ¬ ∀ (F : Type) [Field F] [Finite F], Endorelation.Difunctional ((· ≠ ·) : F → F → Prop) :=
  fun h => Relations.Ne.not_difunctional (S := ZMod 3) (h (ZMod 3))

theorem dense : ¬ ∀ (F : Type) [Field F] [Finite F], Endorelation.Dense ((· ≠ ·) : F → F → Prop) :=
  fun h => Relations.Ne.not_dense_of_two pair two (h (ZMod 2))

theorem complete :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.Complete ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.complete

theorem comparable :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Comparable ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_comparable

theorem incomparable :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Incomparable ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_incomparable

theorem trichotomous :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Trichotomous ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_trichotomous

theorem ferrers :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Ferrers ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_ferrers

theorem semitransitive :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Semitransitive ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_has_increasing_pair

theorem has_least :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.HasLeast ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_has_least

theorem has_greatest :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.HasGreatest ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Relations.Ne.not_subsets_have_least

theorem set_like :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.SetLike ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Endorelation.setLike _

theorem many_to_many :
    ¬ ∀ (F : Type) [Field F] [Finite F], Endorelation.ManyToMany ((· ≠ ·) : F → F → Prop) :=
  fun h => Relations.Ne.not_many_to_many_of_two two (h (ZMod 2))

theorem locally_finite :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.LocallyFinite ((· ≠ ·) : F → F → Prop) :=
  fun F _ _ => Between.finite

end endorelation.fq.ne
