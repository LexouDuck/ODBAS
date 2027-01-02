import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.Divisibility
import Odbas.NearMisses
import Odbas.RelationMoves
import Odbas.Sizes

/-! (ℚ, ∣) -/

namespace endorelation.rat.dvd
open Odbas

private theorem d : Divisibility.Divides (fun a b : ℚ => a ∣ b) 0 := Divisibility.divides
private theorem two : ∃ u v : ℚ, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := ⟨1, 2, one_ne_zero, two_ne_zero, by norm_num⟩

theorem universal : ¬ Endorelation.Universal ((· ∣ ·) : ℚ → ℚ → Prop) := d.not_universal

theorem universal_except : Endorelation.Except.Universal ((· ∣ ·) : ℚ → ℚ → Prop) 0 :=
  d.universal_except

theorem empty : ¬ Endorelation.Empty ((· ∣ ·) : ℚ → ℚ → Prop) := d.not_empty

theorem identity : ¬ Endorelation.Identity ((· ∣ ·) : ℚ → ℚ → Prop) := d.not_identity

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· ∣ ·) : ℚ → ℚ → Prop) :=
  d.not_anti_identity

theorem reflexive : Endorelation.Reflexive ((· ∣ ·) : ℚ → ℚ → Prop) := d.reflexive

theorem anti_reflexive : ¬ Endorelation.AntiReflexive ((· ∣ ·) : ℚ → ℚ → Prop) :=
  d.not_anti_reflexive

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ∣ ·) : ℚ → ℚ → Prop) := d.not_coreflexive

theorem anti_coreflexive : ¬ Endorelation.AntiCoreflexive ((· ∣ ·) : ℚ → ℚ → Prop) :=
  d.not_anti_coreflexive

theorem left_quasi_reflexive : Endorelation.LeftQuasiReflexive ((· ∣ ·) : ℚ → ℚ → Prop) :=
  d.left_quasi_reflexive

theorem right_quasi_reflexive : Endorelation.RightQuasiReflexive ((· ∣ ·) : ℚ → ℚ → Prop) :=
  d.right_quasi_reflexive

theorem symmetric : ¬ Endorelation.Symmetric ((· ∣ ·) : ℚ → ℚ → Prop) := d.not_symmetric

theorem symmetric_except : Endorelation.Except.Symmetric ((· ∣ ·) : ℚ → ℚ → Prop) 0 :=
  d.symmetric_except

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ∣ ·) : ℚ → ℚ → Prop) := d.not_asymmetric

theorem anti_symmetric : ¬ Endorelation.AntiSymmetric ((· ∣ ·) : ℚ → ℚ → Prop) :=
  d.not_anti_symmetric two

theorem anti_asymmetric : ¬ Endorelation.AntiAsymmetric ((· ∣ ·) : ℚ → ℚ → Prop) :=
  d.not_anti_asymmetric

theorem transitive : Endorelation.Transitive ((· ∣ ·) : ℚ → ℚ → Prop) := d.transitive

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· ∣ ·) : ℚ → ℚ → Prop) :=
  d.not_anti_transitive

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ∣ ·) : ℚ → ℚ → Prop) :=
  d.quasi_transitive

theorem well_founded : ¬ Endorelation.WellFounded ((· ∣ ·) : ℚ → ℚ → Prop) := d.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· ∣ ·) : ℚ → ℚ → Prop) := d.left_total

theorem right_total : Endorelation.RightTotal ((· ∣ ·) : ℚ → ℚ → Prop) := d.right_total

theorem left_unique : ¬ Endorelation.LeftUnique ((· ∣ ·) : ℚ → ℚ → Prop) := d.not_left_unique

theorem right_unique : ¬ Endorelation.RightUnique ((· ∣ ·) : ℚ → ℚ → Prop) := d.not_right_unique

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ∣ ·) : ℚ → ℚ → Prop) :=
  d.not_left_euclidean

theorem left_euclidean_except : Endorelation.Except.LeftEuclidean ((· ∣ ·) : ℚ → ℚ → Prop) 0 :=
  d.left_euclidean_except

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· ∣ ·) : ℚ → ℚ → Prop) :=
  d.not_right_euclidean

theorem right_euclidean_except : Endorelation.Except.RightEuclidean ((· ∣ ·) : ℚ → ℚ → Prop) 0 :=
  d.right_euclidean_except

theorem difunctional : ¬ Endorelation.Difunctional ((· ∣ ·) : ℚ → ℚ → Prop) := d.not_difunctional

theorem difunctional_except : Endorelation.Except.Difunctional ((· ∣ ·) : ℚ → ℚ → Prop) 0 :=
  d.difunctional_except

theorem dense : Endorelation.Dense ((· ∣ ·) : ℚ → ℚ → Prop) := d.dense

theorem comparable : Endorelation.Comparable ((· ∣ ·) : ℚ → ℚ → Prop) := d.comparable

theorem incomparable : ¬ Endorelation.Incomparable ((· ∣ ·) : ℚ → ℚ → Prop) := d.not_incomparable

theorem has_increasing_pair : Endorelation.HasIncreasingPair ((· ∣ ·) : ℚ → ℚ → Prop) :=
  d.has_increasing_pair

theorem has_least : Endorelation.HasLeast ((· ∣ ·) : ℚ → ℚ → Prop) := d.has_least

theorem has_greatest : Endorelation.HasGreatest ((· ∣ ·) : ℚ → ℚ → Prop) := d.has_greatest

theorem subsets_have_least : Endorelation.SubsetsHaveLeast ((· ∣ ·) : ℚ → ℚ → Prop) :=
  d.subsets_have_least

theorem cotransitive : Endorelation.Cotransitive ((· ∣ ·) : ℚ → ℚ → Prop) := d.cotransitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ∣ ·) : ℚ → ℚ → Prop) :=
  d.transitivity_of_incomparability

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ∣ ·) : ℚ → ℚ → Prop) := d.not_trichotomous

theorem ferrers : Endorelation.Ferrers ((· ∣ ·) : ℚ → ℚ → Prop) := d.ferrers

theorem semitransitive : Endorelation.Semitransitive ((· ∣ ·) : ℚ → ℚ → Prop) := d.semitransitive

theorem upward_directed : Endorelation.UpwardDirected ((· ∣ ·) : ℚ → ℚ → Prop) :=
  d.upward_directed

theorem downward_directed : Endorelation.DownwardDirected ((· ∣ ·) : ℚ → ℚ → Prop) :=
  d.downward_directed

theorem set_like : Endorelation.SetLike ((· ∣ ·) : ℚ → ℚ → Prop) := Endorelation.setLike _

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ∣ ·) : ℚ → ℚ → Prop) :=
  Between.infinite 1 0 (id : ℚ → ℚ) (fun _ _ h => h) fun n => ⟨one_dvd n, dvd_zero n⟩

theorem rigid : ¬ Endorelation.Rigid ((· ∣ ·) : ℚ → ℚ → Prop) :=
  (RelationMoves.dvd_opposite (A := ℚ) (a := 1) (by norm_num)).not_rigid

end endorelation.rat.dvd
