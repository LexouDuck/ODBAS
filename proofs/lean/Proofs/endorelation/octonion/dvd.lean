import Odbas.Between
import Odbas.Divisibility
import Odbas.NearMisses
import Odbas.Octonions
import Odbas.RelationMoves
import Odbas.Sizes

/-! (𝕆, ∣) -/

namespace endorelation.octonion.dvd
open Odbas

private theorem d : Divisibility.Divides (fun a b : Odbas.Octonion => ∃ c, b = a * c) 0 := Octonion.divides
private theorem two : ∃ u v : Odbas.Octonion, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := ⟨Octonion.i, Octonion.j, Octonion.i_ne, Octonion.j_ne, fun h => by
  have := congrArg (·.1.imI) h; simp [Octonion.i, Octonion.j] at this⟩

theorem universal :
    ¬ Endorelation.Universal (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_universal

theorem universal_except :
    Endorelation.Except.Universal (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  d.universal_except

theorem empty :
    ¬ Endorelation.Empty (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_empty

theorem identity :
    ¬ Endorelation.Identity (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_identity

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_anti_identity

theorem reflexive :
    Endorelation.Reflexive (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.reflexive

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_anti_reflexive

theorem coreflexive :
    ¬ Endorelation.Coreflexive (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_coreflexive

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_anti_coreflexive

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.left_quasi_reflexive

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.right_quasi_reflexive

theorem symmetric :
    ¬ Endorelation.Symmetric (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_symmetric

theorem symmetric_except :
    Endorelation.Except.Symmetric (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  d.symmetric_except

theorem asymmetric :
    ¬ Endorelation.Asymmetric (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_asymmetric

theorem anti_symmetric :
    ¬ Endorelation.AntiSymmetric (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_anti_symmetric two

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_anti_asymmetric

theorem transitive :
    Endorelation.Transitive (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_anti_transitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.quasi_transitive

theorem well_founded :
    ¬ Endorelation.WellFounded (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_well_founded

theorem left_total :
    Endorelation.LeftTotal (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.left_total

theorem right_total :
    Endorelation.RightTotal (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.right_total

theorem left_unique :
    ¬ Endorelation.LeftUnique (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_left_unique

theorem right_unique :
    ¬ Endorelation.RightUnique (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_right_unique

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_left_euclidean

theorem left_euclidean_except :
    Endorelation.Except.LeftEuclidean (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  d.left_euclidean_except

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_right_euclidean

theorem right_euclidean_except :
    Endorelation.Except.RightEuclidean (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  d.right_euclidean_except

theorem difunctional :
    ¬ Endorelation.Difunctional (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_difunctional

theorem difunctional_except :
    Endorelation.Except.Difunctional (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  d.difunctional_except

theorem dense :
    Endorelation.Dense (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.dense

theorem comparable :
    Endorelation.Comparable (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.comparable

theorem incomparable :
    ¬ Endorelation.Incomparable (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_incomparable

theorem has_increasing_pair :
    Endorelation.HasIncreasingPair (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.has_increasing_pair

theorem has_least :
    Endorelation.HasLeast (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.has_least

theorem has_greatest :
    Endorelation.HasGreatest (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.has_greatest

theorem subsets_have_least :
    Endorelation.SubsetsHaveLeast (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.subsets_have_least

theorem cotransitive :
    Endorelation.Cotransitive (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.cotransitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.transitivity_of_incomparability

theorem trichotomous :
    ¬ Endorelation.Trichotomous (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.not_trichotomous

theorem ferrers :
    Endorelation.Ferrers (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.ferrers

theorem semitransitive :
    Endorelation.Semitransitive (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.semitransitive

theorem upward_directed :
    Endorelation.UpwardDirected (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.upward_directed

theorem downward_directed :
    Endorelation.DownwardDirected (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  d.downward_directed

theorem set_like :
    Endorelation.SetLike (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Endorelation.setLike _

private instance : Infinite Odbas.Octonion := .of_injective (fun r : ℝ => r • 1) fun _ _ h => Hypercomplex.real_injective h

theorem locally_finite :
    ¬ Endorelation.LocallyFinite (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Between.infinite 1 0 (id : Odbas.Octonion → Odbas.Octonion) (fun _ _ h => h) fun n =>
    ⟨⟨n, (one_mul n).symm⟩, ⟨0, (mul_zero n).symm⟩⟩

theorem rigid :
    ¬ Endorelation.Rigid (fun a b => ∃ c, b = a * c : Odbas.Octonion → Odbas.Octonion → Prop) :=
  (RelationMoves.times_neg (A := Octonion) (a := 1) fun h => one_ne_zero (α := Octonion) (by
    have e : (2 : ℝ) • (1 : Octonion) = 0 := by rw [two_smul]; nth_rw 1 [← h]; exact neg_add_cancel _
    exact (smul_eq_zero.mp e).resolve_left two_ne_zero)).not_rigid

end endorelation.octonion.dvd
