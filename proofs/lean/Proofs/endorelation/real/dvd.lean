import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.Divisibility
import Odbas.NearMisses
import Odbas.RelationMoves
import Odbas.Sizes

/-! (ℝ, ∣) -/

namespace endorelation.real.dvd
open Odbas

private theorem d : Divisibility.Divides (fun a b : ℝ => a ∣ b) 0 := Divisibility.divides
private theorem two : ∃ u v : ℝ, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := ⟨1, 2, one_ne_zero, two_ne_zero, by norm_num⟩

theorem universal : ¬ Endorelation.Universal ((· ∣ ·) : ℝ → ℝ → Prop) := d.not_universal

theorem universal_except : Endorelation.Except.Universal ((· ∣ ·) : ℝ → ℝ → Prop) 0 :=
  d.universal_except

theorem empty : ¬ Endorelation.Empty ((· ∣ ·) : ℝ → ℝ → Prop) := d.not_empty

theorem identity : ¬ Endorelation.Identity ((· ∣ ·) : ℝ → ℝ → Prop) := d.not_identity

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· ∣ ·) : ℝ → ℝ → Prop) :=
  d.not_anti_identity

theorem reflexive : Endorelation.Reflexive ((· ∣ ·) : ℝ → ℝ → Prop) := d.reflexive

theorem anti_reflexive : ¬ Endorelation.AntiReflexive ((· ∣ ·) : ℝ → ℝ → Prop) :=
  d.not_anti_reflexive

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ∣ ·) : ℝ → ℝ → Prop) := d.not_coreflexive

theorem anti_coreflexive : ¬ Endorelation.AntiCoreflexive ((· ∣ ·) : ℝ → ℝ → Prop) :=
  d.not_anti_coreflexive

theorem left_quasi_reflexive : Endorelation.LeftQuasiReflexive ((· ∣ ·) : ℝ → ℝ → Prop) :=
  d.left_quasi_reflexive

theorem right_quasi_reflexive : Endorelation.RightQuasiReflexive ((· ∣ ·) : ℝ → ℝ → Prop) :=
  d.right_quasi_reflexive

theorem symmetric : ¬ Endorelation.Symmetric ((· ∣ ·) : ℝ → ℝ → Prop) := d.not_symmetric

theorem symmetric_except : Endorelation.Except.Symmetric ((· ∣ ·) : ℝ → ℝ → Prop) 0 :=
  d.symmetric_except

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ∣ ·) : ℝ → ℝ → Prop) := d.not_asymmetric

theorem anti_symmetric : ¬ Endorelation.AntiSymmetric ((· ∣ ·) : ℝ → ℝ → Prop) :=
  d.not_anti_symmetric two

theorem anti_asymmetric : ¬ Endorelation.AntiAsymmetric ((· ∣ ·) : ℝ → ℝ → Prop) :=
  d.not_anti_asymmetric

theorem transitive : Endorelation.Transitive ((· ∣ ·) : ℝ → ℝ → Prop) := d.transitive

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· ∣ ·) : ℝ → ℝ → Prop) :=
  d.not_anti_transitive

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ∣ ·) : ℝ → ℝ → Prop) :=
  d.quasi_transitive

theorem well_founded : ¬ Endorelation.WellFounded ((· ∣ ·) : ℝ → ℝ → Prop) := d.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· ∣ ·) : ℝ → ℝ → Prop) := d.left_total

theorem right_total : Endorelation.RightTotal ((· ∣ ·) : ℝ → ℝ → Prop) := d.right_total

theorem left_unique : ¬ Endorelation.LeftUnique ((· ∣ ·) : ℝ → ℝ → Prop) := d.not_left_unique

theorem right_unique : ¬ Endorelation.RightUnique ((· ∣ ·) : ℝ → ℝ → Prop) := d.not_right_unique

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ∣ ·) : ℝ → ℝ → Prop) :=
  d.not_left_euclidean

theorem left_euclidean_except : Endorelation.Except.LeftEuclidean ((· ∣ ·) : ℝ → ℝ → Prop) 0 :=
  d.left_euclidean_except

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· ∣ ·) : ℝ → ℝ → Prop) :=
  d.not_right_euclidean

theorem right_euclidean_except : Endorelation.Except.RightEuclidean ((· ∣ ·) : ℝ → ℝ → Prop) 0 :=
  d.right_euclidean_except

theorem difunctional : ¬ Endorelation.Difunctional ((· ∣ ·) : ℝ → ℝ → Prop) := d.not_difunctional

theorem difunctional_except : Endorelation.Except.Difunctional ((· ∣ ·) : ℝ → ℝ → Prop) 0 :=
  d.difunctional_except

theorem dense : Endorelation.Dense ((· ∣ ·) : ℝ → ℝ → Prop) := d.dense

theorem comparable : Endorelation.Comparable ((· ∣ ·) : ℝ → ℝ → Prop) := d.comparable

theorem incomparable : ¬ Endorelation.Incomparable ((· ∣ ·) : ℝ → ℝ → Prop) := d.not_incomparable

theorem has_increasing_pair : Endorelation.HasIncreasingPair ((· ∣ ·) : ℝ → ℝ → Prop) :=
  d.has_increasing_pair

theorem has_least : Endorelation.HasLeast ((· ∣ ·) : ℝ → ℝ → Prop) := d.has_least

theorem has_greatest : Endorelation.HasGreatest ((· ∣ ·) : ℝ → ℝ → Prop) := d.has_greatest

theorem subsets_have_least : Endorelation.SubsetsHaveLeast ((· ∣ ·) : ℝ → ℝ → Prop) :=
  d.subsets_have_least

theorem cotransitive : Endorelation.Cotransitive ((· ∣ ·) : ℝ → ℝ → Prop) := d.cotransitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ∣ ·) : ℝ → ℝ → Prop) :=
  d.transitivity_of_incomparability

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ∣ ·) : ℝ → ℝ → Prop) := d.not_trichotomous

theorem ferrers : Endorelation.Ferrers ((· ∣ ·) : ℝ → ℝ → Prop) := d.ferrers

theorem semitransitive : Endorelation.Semitransitive ((· ∣ ·) : ℝ → ℝ → Prop) := d.semitransitive

theorem upward_directed : Endorelation.UpwardDirected ((· ∣ ·) : ℝ → ℝ → Prop) :=
  d.upward_directed

theorem downward_directed : Endorelation.DownwardDirected ((· ∣ ·) : ℝ → ℝ → Prop) :=
  d.downward_directed

theorem set_like : Endorelation.SetLike ((· ∣ ·) : ℝ → ℝ → Prop) := Endorelation.setLike _

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ∣ ·) : ℝ → ℝ → Prop) :=
  Between.infinite 1 0 (id : ℝ → ℝ) (fun _ _ h => h) fun n => ⟨one_dvd n, dvd_zero n⟩

theorem rigid : ¬ Endorelation.Rigid ((· ∣ ·) : ℝ → ℝ → Prop) :=
  (RelationMoves.dvd_opposite (A := ℝ) (a := 1) (by norm_num)).not_rigid

end endorelation.real.dvd
