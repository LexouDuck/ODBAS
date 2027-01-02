import Odbas.Divisibility
import Odbas.NearMisses
import Odbas.Octonions
import Odbas.RelationMoves

/-! (𝕆, ∤) -/

namespace endorelation.octonion.not_dvd
open Odbas

private theorem d : Divisibility.Fails (fun a b : Odbas.Octonion => ¬ ∃ c, b = a * c) 0 := (Octonion.divides).not
private theorem two : ∃ u v : Odbas.Octonion, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := ⟨Octonion.i, Octonion.j, Octonion.i_ne, Octonion.j_ne, fun h => by
  have := congrArg (·.1.imI) h; simp [Octonion.i, Octonion.j] at this⟩

theorem universal :
    ¬ Endorelation.Universal (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_universal

theorem empty :
    ¬ Endorelation.Empty (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_empty

theorem empty_except :
    Endorelation.Except.Empty (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  d.empty_except

theorem identity :
    ¬ Endorelation.Identity (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_identity

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_anti_identity

theorem reflexive :
    ¬ Endorelation.Reflexive (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_reflexive

theorem anti_reflexive :
    Endorelation.AntiReflexive (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.anti_reflexive

theorem coreflexive :
    ¬ Endorelation.Coreflexive (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_coreflexive

theorem coreflexive_except :
    Endorelation.Except.Coreflexive (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  d.coreflexive_except

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.anti_coreflexive

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_left_quasi_reflexive

theorem left_quasi_reflexive_except :
    Endorelation.Except.LeftQuasiReflexive (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  d.left_quasi_reflexive_except

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_right_quasi_reflexive

theorem right_quasi_reflexive_except :
    Endorelation.Except.RightQuasiReflexive (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  d.right_quasi_reflexive_except

theorem symmetric :
    ¬ Endorelation.Symmetric (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_symmetric

theorem symmetric_except :
    Endorelation.Except.Symmetric (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  d.symmetric_except

theorem asymmetric :
    Endorelation.Asymmetric (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.asymmetric

theorem anti_symmetric :
    Endorelation.AntiSymmetric (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.anti_symmetric

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.anti_asymmetric

theorem transitive :
    Endorelation.Transitive (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.transitive

theorem anti_transitive :
    Endorelation.AntiTransitive (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.anti_transitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.quasi_transitive

theorem well_founded :
    Endorelation.WellFounded (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.well_founded

theorem left_total :
    ¬ Endorelation.LeftTotal (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_left_total

theorem right_total :
    ¬ Endorelation.RightTotal (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_right_total

theorem right_total_except :
    Endorelation.Except.RightTotal (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  d.right_total_except

theorem left_unique :
    Endorelation.LeftUnique (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.left_unique

theorem right_unique :
    ¬ Endorelation.RightUnique (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_right_unique two

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_left_euclidean

theorem left_euclidean_except :
    Endorelation.Except.LeftEuclidean (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  d.left_euclidean_except

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_right_euclidean

theorem right_euclidean_except :
    Endorelation.Except.RightEuclidean (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  d.right_euclidean_except

theorem difunctional :
    Endorelation.Difunctional (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.difunctional

theorem dense :
    ¬ Endorelation.Dense (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_dense

theorem dense_except :
    Endorelation.Except.Dense (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  d.dense_except

theorem comparable :
    ¬ Endorelation.Comparable (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_incomparable

theorem incomparable_except :
    Endorelation.Except.Incomparable (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  d.incomparable_except

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_has_increasing_pair

theorem has_least :
    ¬ Endorelation.HasLeast (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_has_least

theorem has_least_except :
    Endorelation.Except.HasLeast (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  d.has_least_except

theorem has_greatest :
    ¬ Endorelation.HasGreatest (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_subsets_have_least

theorem cotransitive :
    Endorelation.Cotransitive (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.cotransitive

theorem complete :
    ¬ Endorelation.Complete (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_complete two

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.transitivity_of_incomparability

theorem trichotomous :
    ¬ Endorelation.Trichotomous (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_trichotomous two

theorem ferrers :
    Endorelation.Ferrers (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.ferrers

theorem semitransitive :
    Endorelation.Semitransitive (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.semitransitive

theorem upward_directed :
    ¬ Endorelation.UpwardDirected (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_upward_directed

theorem downward_directed :
    ¬ Endorelation.DownwardDirected (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_downward_directed

theorem downward_directed_except :
    Endorelation.Except.DownwardDirected (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  d.downward_directed_except

theorem set_like :
    Endorelation.SetLike (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Endorelation.setLike _

theorem rigid :
    ¬ Endorelation.Rigid (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  (RelationMoves.times_neg (A := Octonion) (a := 1) fun h => one_ne_zero (α := Octonion) (by
    have e : (2 : ℝ) • (1 : Octonion) = 0 := by rw [two_smul]; nth_rw 1 [← h]; exact neg_add_cancel _
    exact (smul_eq_zero.mp e).resolve_left two_ne_zero)).compl.not_rigid

theorem confluent :
    ¬ Endorelation.Confluent (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  RelationMoves.stuck (a := 0) (b := 1) (c := -1) (fun ⟨c, h⟩ => one_ne_zero (h.trans (zero_mul c)))
    (fun ⟨c, h⟩ => neg_ne_zero.mpr one_ne_zero (h.trans (zero_mul c))) (fun h => one_ne_zero (α := Octonion) (by
    have e : (2 : ℝ) • (1 : Octonion) = 0 := by rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
    exact (smul_eq_zero.mp e).resolve_left two_ne_zero)) (fun x h => h ⟨x, (one_mul x).symm⟩) (fun x h => h ⟨-x, by simp⟩)

theorem conversely_well_founded :
    Endorelation.ConverselyWellFounded (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  RelationMoves.one_step fun a b c h k => ((Octonion.divides.not.iff a b).mp h).2 ((Octonion.divides.not.iff b c).mp k).1

theorem circular :
    Endorelation.Circular (fun a b => ¬ ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  fun a b c h k => absurd ((Octonion.divides.not.iff b c).mp k).1 ((Octonion.divides.not.iff a b).mp h).2

end endorelation.octonion.not_dvd
