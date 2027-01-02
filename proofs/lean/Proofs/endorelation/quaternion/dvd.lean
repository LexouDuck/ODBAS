import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.Divisibility
import Odbas.NearMisses
import Odbas.RelationMoves
import Odbas.Sizes

/-! (ℍ, ∣) -/

namespace endorelation.quaternion.dvd
open Odbas

private theorem d : Divisibility.Divides (fun a b : Quaternion ℝ => a ∣ b) 0 := Divisibility.divides
private theorem two : ∃ u v : Quaternion ℝ, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := ⟨1, -1, one_ne_zero, neg_ne_zero.mpr one_ne_zero, fun h => by
  have := congrArg (·.re) h; norm_num at this⟩

theorem universal : ¬ Endorelation.Universal ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_universal

theorem universal_except :
    Endorelation.Except.Universal ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  d.universal_except

theorem empty : ¬ Endorelation.Empty ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) := d.not_empty

theorem identity : ¬ Endorelation.Identity ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_identity

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_anti_identity

theorem reflexive : Endorelation.Reflexive ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.reflexive

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_anti_reflexive

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_coreflexive

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_anti_coreflexive

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.left_quasi_reflexive

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.right_quasi_reflexive

theorem symmetric : ¬ Endorelation.Symmetric ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_symmetric

theorem symmetric_except :
    Endorelation.Except.Symmetric ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  d.symmetric_except

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_asymmetric

theorem anti_symmetric :
    ¬ Endorelation.AntiSymmetric ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_anti_symmetric two

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_anti_asymmetric

theorem transitive : Endorelation.Transitive ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_anti_transitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.quasi_transitive

theorem well_founded : ¬ Endorelation.WellFounded ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.left_total

theorem right_total : Endorelation.RightTotal ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.right_total

theorem left_unique : ¬ Endorelation.LeftUnique ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_left_unique

theorem right_unique : ¬ Endorelation.RightUnique ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_right_unique

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_left_euclidean

theorem left_euclidean_except :
    Endorelation.Except.LeftEuclidean ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  d.left_euclidean_except

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_right_euclidean

theorem right_euclidean_except :
    Endorelation.Except.RightEuclidean ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  d.right_euclidean_except

theorem difunctional :
    ¬ Endorelation.Difunctional ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_difunctional

theorem difunctional_except :
    Endorelation.Except.Difunctional ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  d.difunctional_except

theorem dense : Endorelation.Dense ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) := d.dense

theorem comparable : Endorelation.Comparable ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_incomparable

theorem has_increasing_pair :
    Endorelation.HasIncreasingPair ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.has_increasing_pair

theorem has_least : Endorelation.HasLeast ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.has_least

theorem has_greatest : Endorelation.HasGreatest ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.has_greatest

theorem subsets_have_least :
    Endorelation.SubsetsHaveLeast ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.subsets_have_least

theorem cotransitive : Endorelation.Cotransitive ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.cotransitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.transitivity_of_incomparability

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.not_trichotomous

theorem ferrers : Endorelation.Ferrers ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) := d.ferrers

theorem semitransitive :
    Endorelation.Semitransitive ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) := d.semitransitive

theorem upward_directed :
    Endorelation.UpwardDirected ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.upward_directed

theorem downward_directed :
    Endorelation.DownwardDirected ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  d.downward_directed

theorem set_like : Endorelation.SetLike ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Endorelation.setLike _

private instance : Infinite (Quaternion ℝ) := .of_injective (fun r : ℝ => r • 1) fun _ _ h => Hypercomplex.real_injective h

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Between.infinite 1 0 (id : Quaternion ℝ → Quaternion ℝ) (fun _ _ h => h) fun n => ⟨one_dvd n, dvd_zero n⟩

theorem rigid : ¬ Endorelation.Rigid ((· ∣ ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  (RelationMoves.dvd_opposite (A := Quaternion ℝ) (a := 1) fun h => by have := congrArg QuaternionAlgebra.re h; norm_num at this).not_rigid

end endorelation.quaternion.dvd
