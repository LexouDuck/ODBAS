import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sets.Opens
import Odbas
import Odbas.Between
import Odbas.Complete
import Odbas.Moves
import Odbas.OpenSets

/-! (𝒪(ℝ), ⊂) -/

namespace endorelation.open_sets.ssubset
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Strict.not_universal Bounded.Strict.strict

theorem empty :
    ¬ Endorelation.Empty ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Pair.not_empty OpenSets.chain.toPair

theorem identity :
    ¬ Endorelation.Identity ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Strict.not_identity Bounded.Strict.strict

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Pair.not_anti_identity OpenSets.chain.toPair

theorem reflexive :
    ¬ Endorelation.Reflexive ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Strict.not_reflexive Bounded.Strict.strict

theorem anti_reflexive :
    Endorelation.AntiReflexive ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Strict.anti_reflexive Bounded.Strict.strict

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Pair.not_coreflexive OpenSets.chain.toPair

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Strict.anti_coreflexive Bounded.Strict.strict

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Pair.not_left_quasi_reflexive OpenSets.chain.toPair

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Pair.not_right_quasi_reflexive OpenSets.chain.toPair

theorem symmetric :
    ¬ Endorelation.Symmetric ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Pair.not_symmetric OpenSets.chain.toPair

theorem asymmetric :
    Endorelation.Asymmetric ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Strict.asymmetric Bounded.Strict.strict

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Strict.anti_symmetric Bounded.Strict.strict

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Strict.anti_asymmetric Bounded.Strict.strict

theorem transitive :
    Endorelation.Transitive ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Strict.transitive Bounded.Strict.strict

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Chain.not_anti_transitive OpenSets.chain

theorem circular :
    ¬ Endorelation.Circular ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => absurd (h (OpenSets.listed ∅) (OpenSets.listed {0}) (OpenSets.listed {0, 1})) (by compare_lists)

theorem confluent :
    Endorelation.Confluent ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  RelationMoves.toward (z := ⊤) fun a => (eq_or_ne a ⊤).imp id lt_top_iff_ne_top.mpr

theorem cotransitive :
    ¬ Endorelation.Cotransitive ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => absurd (h (OpenSets.listed {0}) (OpenSets.listed {2}) (OpenSets.listed {0, 1})) (by compare_lists)

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Strict.quasi_transitive Bounded.Strict.strict

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => absurd (h (OpenSets.listed {0}) (OpenSets.listed {2}) (OpenSets.listed {0, 1})) (by compare_lists)

theorem well_founded :
    ¬ Endorelation.WellFounded ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.not_well_founded OpenSets.above OpenSets.descends

theorem conversely_well_founded :
    ¬ Endorelation.ConverselyWellFounded ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => by
  obtain ⟨_, ⟨n, rfl⟩, l⟩ := h (fun s => ∃ n, s = OpenSets.under n) ⟨_, 0, rfl⟩
  exact l _ ⟨n + 1, rfl⟩ (OpenSets.climbs n)

theorem left_total :
    ¬ Endorelation.LeftTotal ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.not_left_total (m := (⊤ : OpenSets.Open)) fun _ => not_top_lt

theorem right_total :
    ¬ Endorelation.RightTotal ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.not_right_total (m := (⊥ : OpenSets.Open)) fun _ => not_lt_bot

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Chain.not_left_unique OpenSets.chain

theorem right_unique :
    ¬ Endorelation.RightUnique ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Chain.not_right_unique OpenSets.chain

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Pair.not_left_euclidean OpenSets.chain.toPair

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Pair.not_right_euclidean OpenSets.chain.toPair

theorem difunctional :
    ¬ Endorelation.Difunctional ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Chain.not_difunctional OpenSets.chain

theorem downward_directed :
    ¬ Endorelation.DownwardDirected ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.not_downward_directed (m := (⊥ : OpenSets.Open)) fun _ => not_lt_bot

theorem upward_directed :
    ¬ Endorelation.UpwardDirected ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.not_upward_directed (m := (⊤ : OpenSets.Open)) fun _ => not_top_lt

theorem locally_finite :
    ¬ Endorelation.LocallyFinite ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Between.infinite ⊥ ⊤ OpenSets.single (fun _ _ h => OpenSets.single_le.mp h.le) fun n => ⟨bot_lt_iff_ne_bot.mpr (OpenSets.single_ne_bot n), lt_top_iff_ne_top.mpr (OpenSets.single_ne_top n)⟩

theorem complete :
    ¬ Endorelation.Complete ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => absurd (h (OpenSets.listed {0}) (OpenSets.listed {1})) (by compare_lists)

theorem comparable :
    ¬ Endorelation.Comparable ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Strict.not_comparable Bounded.Strict.strict

theorem incomparable :
    ¬ Endorelation.Incomparable ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Pair.not_incomparable OpenSets.chain.toPair

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => absurd (h (OpenSets.listed {0}) (OpenSets.listed {1})) (by compare_lists)

theorem set_like :
    Endorelation.SetLike ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Endorelation.setLike _

theorem ferrers :
    ¬ Endorelation.Ferrers ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => absurd (h (OpenSets.listed {0}) (OpenSets.listed {0, 1}) (OpenSets.listed {2}) (OpenSets.listed {1, 2})) (by compare_lists)

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => absurd (h (OpenSets.listed {0}) (OpenSets.listed {0, 1}) (OpenSets.listed {0, 1, 2}) (OpenSets.listed {3})) (by compare_lists)

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Strict.not_has_increasing_pair Bounded.Strict.strict

theorem has_least :
    ¬ Endorelation.HasLeast ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Strict.not_has_least Bounded.Strict.strict

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Strict.not_has_greatest Bounded.Strict.strict

theorem rigid :
    ¬ Endorelation.Rigid ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  ((RelationMoves.twice (R := ((· ≤ ·) : OpenSets.Open → OpenSets.Open → Prop)) OpenSets.turned OpenSets.turned_turned (fun _ _ h _ k => h k) _ OpenSets.turned_left).proper fun _ _ => lt_iff_le_not_ge).not_rigid

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Strict.not_subsets_have_least Bounded.Strict.strict

theorem dense :
    ¬ Endorelation.Dense ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => OpenSets.nothing_between (h _ _ (lt_top_iff_ne_top.mpr OpenSets.both_ne))

theorem left_total_except :
    Endorelation.Except.LeftTotal ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) ⊤ :=
  fun _ h => ⟨⊤, lt_top_iff_ne_top.mpr h⟩

theorem right_total_except :
    Endorelation.Except.RightTotal ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) ⊥ :=
  fun _ h => ⟨⊥, bot_lt_iff_ne_bot.mpr h⟩

theorem upward_directed_except :
    Endorelation.Except.UpwardDirected ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) ⊤ :=
  fun _ _ h k => ⟨⊤, lt_top_iff_ne_top.mpr h, lt_top_iff_ne_top.mpr k⟩

theorem downward_directed_except :
    Endorelation.Except.DownwardDirected ((· < ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) ⊥ :=
  fun _ _ h k => ⟨⊥, bot_lt_iff_ne_bot.mpr h, bot_lt_iff_ne_bot.mpr k⟩

end endorelation.open_sets.ssubset
