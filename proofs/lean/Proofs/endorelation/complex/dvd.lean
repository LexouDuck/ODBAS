import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.Divisibility
import Odbas.NearMisses
import Odbas.RelationMoves
import Odbas.Sizes

/-! (ℂ, ∣) -/

namespace endorelation.complex.dvd
open Odbas

private theorem d : Divisibility.Divides (fun a b : ℂ => a ∣ b) 0 := Divisibility.divides
private theorem two : ∃ u v : ℂ, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := ⟨1, 2, one_ne_zero, two_ne_zero, by norm_num⟩

theorem universal : ¬ Endorelation.Universal ((· ∣ ·) : ℂ → ℂ → Prop) := d.not_universal

theorem universal_except : Endorelation.Except.Universal ((· ∣ ·) : ℂ → ℂ → Prop) 0 :=
  d.universal_except

theorem empty : ¬ Endorelation.Empty ((· ∣ ·) : ℂ → ℂ → Prop) := d.not_empty

theorem identity : ¬ Endorelation.Identity ((· ∣ ·) : ℂ → ℂ → Prop) := d.not_identity

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· ∣ ·) : ℂ → ℂ → Prop) :=
  d.not_anti_identity

theorem reflexive : Endorelation.Reflexive ((· ∣ ·) : ℂ → ℂ → Prop) := d.reflexive

theorem anti_reflexive : ¬ Endorelation.AntiReflexive ((· ∣ ·) : ℂ → ℂ → Prop) :=
  d.not_anti_reflexive

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ∣ ·) : ℂ → ℂ → Prop) := d.not_coreflexive

theorem anti_coreflexive : ¬ Endorelation.AntiCoreflexive ((· ∣ ·) : ℂ → ℂ → Prop) :=
  d.not_anti_coreflexive

theorem left_quasi_reflexive : Endorelation.LeftQuasiReflexive ((· ∣ ·) : ℂ → ℂ → Prop) :=
  d.left_quasi_reflexive

theorem right_quasi_reflexive : Endorelation.RightQuasiReflexive ((· ∣ ·) : ℂ → ℂ → Prop) :=
  d.right_quasi_reflexive

theorem symmetric : ¬ Endorelation.Symmetric ((· ∣ ·) : ℂ → ℂ → Prop) := d.not_symmetric

theorem symmetric_except : Endorelation.Except.Symmetric ((· ∣ ·) : ℂ → ℂ → Prop) 0 :=
  d.symmetric_except

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ∣ ·) : ℂ → ℂ → Prop) := d.not_asymmetric

theorem anti_symmetric : ¬ Endorelation.AntiSymmetric ((· ∣ ·) : ℂ → ℂ → Prop) :=
  d.not_anti_symmetric two

theorem anti_asymmetric : ¬ Endorelation.AntiAsymmetric ((· ∣ ·) : ℂ → ℂ → Prop) :=
  d.not_anti_asymmetric

theorem transitive : Endorelation.Transitive ((· ∣ ·) : ℂ → ℂ → Prop) := d.transitive

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· ∣ ·) : ℂ → ℂ → Prop) :=
  d.not_anti_transitive

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ∣ ·) : ℂ → ℂ → Prop) :=
  d.quasi_transitive

theorem well_founded : ¬ Endorelation.WellFounded ((· ∣ ·) : ℂ → ℂ → Prop) := d.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· ∣ ·) : ℂ → ℂ → Prop) := d.left_total

theorem right_total : Endorelation.RightTotal ((· ∣ ·) : ℂ → ℂ → Prop) := d.right_total

theorem left_unique : ¬ Endorelation.LeftUnique ((· ∣ ·) : ℂ → ℂ → Prop) := d.not_left_unique

theorem right_unique : ¬ Endorelation.RightUnique ((· ∣ ·) : ℂ → ℂ → Prop) := d.not_right_unique

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ∣ ·) : ℂ → ℂ → Prop) :=
  d.not_left_euclidean

theorem left_euclidean_except : Endorelation.Except.LeftEuclidean ((· ∣ ·) : ℂ → ℂ → Prop) 0 :=
  d.left_euclidean_except

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· ∣ ·) : ℂ → ℂ → Prop) :=
  d.not_right_euclidean

theorem right_euclidean_except : Endorelation.Except.RightEuclidean ((· ∣ ·) : ℂ → ℂ → Prop) 0 :=
  d.right_euclidean_except

theorem difunctional : ¬ Endorelation.Difunctional ((· ∣ ·) : ℂ → ℂ → Prop) := d.not_difunctional

theorem difunctional_except : Endorelation.Except.Difunctional ((· ∣ ·) : ℂ → ℂ → Prop) 0 :=
  d.difunctional_except

theorem dense : Endorelation.Dense ((· ∣ ·) : ℂ → ℂ → Prop) := d.dense

theorem comparable : Endorelation.Comparable ((· ∣ ·) : ℂ → ℂ → Prop) := d.comparable

theorem incomparable : ¬ Endorelation.Incomparable ((· ∣ ·) : ℂ → ℂ → Prop) := d.not_incomparable

theorem has_increasing_pair : Endorelation.HasIncreasingPair ((· ∣ ·) : ℂ → ℂ → Prop) :=
  d.has_increasing_pair

theorem has_least : Endorelation.HasLeast ((· ∣ ·) : ℂ → ℂ → Prop) := d.has_least

theorem has_greatest : Endorelation.HasGreatest ((· ∣ ·) : ℂ → ℂ → Prop) := d.has_greatest

theorem subsets_have_least : Endorelation.SubsetsHaveLeast ((· ∣ ·) : ℂ → ℂ → Prop) :=
  d.subsets_have_least

theorem cotransitive : Endorelation.Cotransitive ((· ∣ ·) : ℂ → ℂ → Prop) := d.cotransitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ∣ ·) : ℂ → ℂ → Prop) :=
  d.transitivity_of_incomparability

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ∣ ·) : ℂ → ℂ → Prop) := d.not_trichotomous

theorem ferrers : Endorelation.Ferrers ((· ∣ ·) : ℂ → ℂ → Prop) := d.ferrers

theorem semitransitive : Endorelation.Semitransitive ((· ∣ ·) : ℂ → ℂ → Prop) := d.semitransitive

theorem upward_directed : Endorelation.UpwardDirected ((· ∣ ·) : ℂ → ℂ → Prop) :=
  d.upward_directed

theorem downward_directed : Endorelation.DownwardDirected ((· ∣ ·) : ℂ → ℂ → Prop) :=
  d.downward_directed

theorem set_like : Endorelation.SetLike ((· ∣ ·) : ℂ → ℂ → Prop) := Endorelation.setLike _

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ∣ ·) : ℂ → ℂ → Prop) :=
  Between.infinite 1 0 (id : ℂ → ℂ) (fun _ _ h => h) fun n => ⟨one_dvd n, dvd_zero n⟩

theorem rigid : ¬ Endorelation.Rigid ((· ∣ ·) : ℂ → ℂ → Prop) :=
  (RelationMoves.dvd_opposite (A := ℂ) (a := 1) (by norm_num)).not_rigid

end endorelation.complex.dvd
