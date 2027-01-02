import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Odbas.Between
import Odbas.Divisibility
import Odbas.NearMisses
import Odbas.RelationMoves

/-! (𝔽ₚ, ∣) -/

namespace endorelation.fp.dvd
open Odbas

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
private theorem d (p : ℕ) [Fact p.Prime] : Divisibility.Divides (fun a b : ZMod p => a ∣ b) 0 := Divisibility.divides
private theorem two : ∃ u v : ZMod 3, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := ⟨1, 2, by decide⟩

theorem universal :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Universal ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_universal

theorem universal_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.Universal ((· ∣ ·) : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (d p).universal_except

theorem empty :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Empty ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_empty

theorem identity :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Identity ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_identity

theorem anti_identity :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiIdentity ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_anti_identity

theorem reflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Reflexive ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).reflexive

theorem anti_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiReflexive ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_anti_reflexive

theorem coreflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Coreflexive ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_coreflexive

theorem anti_coreflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiCoreflexive ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LeftQuasiReflexive ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.RightQuasiReflexive ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).right_quasi_reflexive

theorem symmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Symmetric ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_symmetric

theorem symmetric_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.Symmetric ((· ∣ ·) : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (d p).symmetric_except

theorem asymmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Asymmetric ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_asymmetric

theorem anti_symmetric :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiSymmetric ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun h => (d 3).not_anti_symmetric two (h 3)

theorem anti_asymmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiAsymmetric ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_anti_asymmetric

theorem transitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Transitive ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).transitive

theorem anti_transitive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiTransitive ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_anti_transitive

theorem quasi_transitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.QuasiTransitive ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).quasi_transitive

theorem well_founded :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.WellFounded ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_well_founded

theorem left_total :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LeftTotal ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).left_total

theorem right_total :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.RightTotal ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).right_total

theorem left_unique :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LeftUnique ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_left_unique

theorem right_unique :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.RightUnique ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_right_unique

theorem left_euclidean :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LeftEuclidean ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_left_euclidean

theorem left_euclidean_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.LeftEuclidean ((· ∣ ·) : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (d p).left_euclidean_except

theorem right_euclidean :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.RightEuclidean ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_right_euclidean

theorem right_euclidean_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.RightEuclidean ((· ∣ ·) : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (d p).right_euclidean_except

theorem difunctional :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Difunctional ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_difunctional

theorem difunctional_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.Difunctional ((· ∣ ·) : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (d p).difunctional_except

theorem dense : ∀ (p : ℕ) [Fact p.Prime], Endorelation.Dense ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).dense

theorem comparable :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Comparable ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).comparable

theorem incomparable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Incomparable ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_incomparable

theorem has_increasing_pair :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.HasIncreasingPair ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).has_increasing_pair

theorem has_least :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.HasLeast ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).has_least

theorem has_greatest :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.HasGreatest ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).has_greatest

theorem subsets_have_least :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.SubsetsHaveLeast ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).subsets_have_least

theorem cotransitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Cotransitive ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).cotransitive

theorem transitivity_of_incomparability :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.TransitivityOfIncomparability ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).transitivity_of_incomparability

theorem trichotomous :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Trichotomous ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_trichotomous

theorem ferrers :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Ferrers ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).ferrers

theorem semitransitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Semitransitive ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).semitransitive

theorem upward_directed :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.UpwardDirected ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).upward_directed

theorem downward_directed :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.DownwardDirected ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).downward_directed

theorem many_to_many :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.ManyToMany ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => ⟨left_unique p, right_unique p⟩

theorem set_like :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.SetLike ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Endorelation.setLike _

theorem locally_finite :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LocallyFinite ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun p _ => Between.finite

theorem rigid : ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.Rigid ((· ∣ ·) : ZMod p → ZMod p → Prop) :=
  fun h => (RelationMoves.dvd_opposite (A := ZMod 3) (a := 1) (by decide)).not_rigid (@h 3 ⟨Nat.prime_three⟩)

end endorelation.fp.dvd
