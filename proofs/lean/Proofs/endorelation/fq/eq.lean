import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Odbas.Relations

/-! (𝔽_q, =) -/

namespace endorelation.fq.eq
open Odbas

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem universal :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Universal ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_universal

theorem empty : ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Empty ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_empty

theorem identity :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.Identity ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.identity

theorem anti_identity :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.AntiIdentity ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_anti_identity

theorem reflexive :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.Reflexive ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.reflexive

theorem anti_reflexive :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.AntiReflexive ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_anti_reflexive

theorem coreflexive :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.Coreflexive ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.coreflexive

theorem anti_coreflexive :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.AntiCoreflexive ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.LeftQuasiReflexive ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.RightQuasiReflexive ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.right_quasi_reflexive

theorem symmetric :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.Symmetric ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.symmetric

theorem asymmetric :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Asymmetric ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_asymmetric

theorem anti_symmetric :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.AntiSymmetric ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.AntiAsymmetric ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_anti_asymmetric

theorem transitive :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.Transitive ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.transitive

theorem anti_transitive :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.AntiTransitive ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_anti_transitive

theorem cotransitive :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Cotransitive ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_cotransitive

theorem quasi_transitive :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.QuasiTransitive ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_transitivity_of_incomparability

theorem well_founded :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.WellFounded ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_well_founded

theorem left_total :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.LeftTotal ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.left_total

theorem right_total :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.RightTotal ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.right_total

theorem left_unique :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.LeftUnique ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.left_unique

theorem right_unique :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.RightUnique ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.right_unique

theorem left_euclidean :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.LeftEuclidean ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.left_euclidean

theorem right_euclidean :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.RightEuclidean ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.right_euclidean

theorem downward_directed :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.DownwardDirected ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_downward_directed

theorem upward_directed :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.UpwardDirected ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_upward_directed

theorem difunctional :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.Difunctional ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.difunctional

theorem dense : ∀ (F : Type) [Field F] [Finite F], Endorelation.Dense ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.dense

theorem complete :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Complete ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_complete

theorem comparable :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Comparable ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_comparable

theorem incomparable :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Incomparable ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_incomparable

theorem trichotomous :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Trichotomous ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_trichotomous

theorem ferrers :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Ferrers ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_ferrers

theorem semitransitive :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.Semitransitive ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_semitransitive

theorem has_increasing_pair :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.HasIncreasingPair ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.has_increasing_pair

theorem has_least :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.HasLeast ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_has_least

theorem has_greatest :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.HasGreatest ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_has_greatest

theorem subsets_have_least :
    ∀ (F : Type) [Field F] [Finite F], ¬ Endorelation.SubsetsHaveLeast ((· = ·) : F → F → Prop) :=
  fun F _ _ => Relations.Eq.not_subsets_have_least

theorem set_like :
    ∀ (F : Type) [Field F] [Finite F], Endorelation.SetLike ((· = ·) : F → F → Prop) :=
  fun F _ _ => Endorelation.setLike _

end endorelation.fq.eq
