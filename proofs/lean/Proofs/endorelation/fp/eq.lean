import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Odbas.Relations

/-! (𝔽ₚ, =) -/

namespace endorelation.fp.eq
open Odbas

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem universal :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Universal ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_universal

theorem empty :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Empty ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_empty

theorem identity :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Identity ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.identity

theorem anti_identity :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiIdentity ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_anti_identity

theorem reflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Reflexive ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.reflexive

theorem anti_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiReflexive ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_anti_reflexive

theorem coreflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Coreflexive ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.coreflexive

theorem anti_coreflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiCoreflexive ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LeftQuasiReflexive ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.RightQuasiReflexive ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.right_quasi_reflexive

theorem symmetric :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Symmetric ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.symmetric

theorem asymmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Asymmetric ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_asymmetric

theorem anti_symmetric :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiSymmetric ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiAsymmetric ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_anti_asymmetric

theorem transitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Transitive ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.transitive

theorem anti_transitive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiTransitive ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_anti_transitive

theorem cotransitive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Cotransitive ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_cotransitive

theorem quasi_transitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.QuasiTransitive ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_transitivity_of_incomparability

theorem well_founded :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.WellFounded ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_well_founded

theorem left_total :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LeftTotal ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.left_total

theorem right_total :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.RightTotal ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.right_total

theorem left_unique :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LeftUnique ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.left_unique

theorem right_unique :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.RightUnique ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.right_unique

theorem left_euclidean :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LeftEuclidean ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.left_euclidean

theorem right_euclidean :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.RightEuclidean ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.right_euclidean

theorem downward_directed :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.DownwardDirected ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_downward_directed

theorem upward_directed :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.UpwardDirected ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_upward_directed

theorem difunctional :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Difunctional ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.difunctional

theorem dense : ∀ (p : ℕ) [Fact p.Prime], Endorelation.Dense ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.dense

theorem complete :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Complete ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_complete

theorem comparable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Comparable ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_comparable

theorem incomparable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Incomparable ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_incomparable

theorem trichotomous :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Trichotomous ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_trichotomous

theorem ferrers :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Ferrers ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_ferrers

theorem semitransitive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Semitransitive ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_semitransitive

theorem has_increasing_pair :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.HasIncreasingPair ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.has_increasing_pair

theorem has_least :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasLeast ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_has_least

theorem has_greatest :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasGreatest ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_has_greatest

theorem subsets_have_least :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.SubsetsHaveLeast ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Relations.Eq.not_subsets_have_least

theorem set_like :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.SetLike ((· = ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Endorelation.setLike _

end endorelation.fp.eq
