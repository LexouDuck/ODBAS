import Odbas
import Odbas.Between
import Odbas.Complete
import Odbas.FiniteCofinite
import Odbas.FiniteCofiniteFacts
import Odbas.Moves

/-! (FC(ℕ), ⊂) -/

namespace endorelation.finite_cofinite.ssubset
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Strict.not_universal Bounded.Strict.strict

theorem empty : ¬ Endorelation.Empty ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Pair.not_empty FiniteCofinite.chain.toPair

theorem identity :
    ¬ Endorelation.Identity ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Strict.not_identity Bounded.Strict.strict

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Pair.not_anti_identity FiniteCofinite.chain.toPair

theorem reflexive :
    ¬ Endorelation.Reflexive ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Strict.not_reflexive Bounded.Strict.strict

theorem anti_reflexive :
    Endorelation.AntiReflexive ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Strict.anti_reflexive Bounded.Strict.strict

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Pair.not_coreflexive FiniteCofinite.chain.toPair

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Strict.anti_coreflexive Bounded.Strict.strict

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Pair.not_left_quasi_reflexive FiniteCofinite.chain.toPair

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Pair.not_right_quasi_reflexive FiniteCofinite.chain.toPair

theorem symmetric :
    ¬ Endorelation.Symmetric ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Pair.not_symmetric FiniteCofinite.chain.toPair

theorem asymmetric :
    Endorelation.Asymmetric ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Strict.asymmetric Bounded.Strict.strict

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Strict.anti_symmetric Bounded.Strict.strict

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Strict.anti_asymmetric Bounded.Strict.strict

theorem transitive :
    Endorelation.Transitive ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Strict.transitive Bounded.Strict.strict

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Chain.not_anti_transitive FiniteCofinite.chain

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Strict.quasi_transitive Bounded.Strict.strict

theorem well_founded :
    ¬ Endorelation.WellFounded ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.not_well_founded FiniteCofinite.from_ FiniteCofinite.descends

theorem left_total :
    ¬ Endorelation.LeftTotal ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.not_left_total (m := (⊤ : FiniteCofinite)) fun _ => not_top_lt

theorem right_total :
    ¬ Endorelation.RightTotal ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.not_right_total (m := (⊥ : FiniteCofinite)) fun _ => not_lt_bot

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Chain.not_left_unique FiniteCofinite.chain

theorem right_unique :
    ¬ Endorelation.RightUnique ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Chain.not_right_unique FiniteCofinite.chain

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Pair.not_left_euclidean FiniteCofinite.chain.toPair

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Pair.not_right_euclidean FiniteCofinite.chain.toPair

theorem difunctional :
    ¬ Endorelation.Difunctional ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Chain.not_difunctional FiniteCofinite.chain

theorem downward_directed :
    ¬ Endorelation.DownwardDirected ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.not_downward_directed (m := (⊥ : FiniteCofinite)) fun _ => not_lt_bot

theorem upward_directed :
    ¬ Endorelation.UpwardDirected ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.not_upward_directed (m := (⊤ : FiniteCofinite)) fun _ => not_top_lt

theorem comparable :
    ¬ Endorelation.Comparable ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Strict.not_comparable Bounded.Strict.strict

theorem incomparable :
    ¬ Endorelation.Incomparable ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Pair.not_incomparable FiniteCofinite.chain.toPair

theorem set_like :
    Endorelation.SetLike ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Endorelation.setLike _

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Strict.not_has_increasing_pair Bounded.Strict.strict

theorem has_least :
    ¬ Endorelation.HasLeast ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Strict.not_has_least Bounded.Strict.strict

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Strict.not_has_greatest Bounded.Strict.strict

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Relations.Strict.not_subsets_have_least Bounded.Strict.strict

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  fun h => absurd (h (FiniteCofinite.listed {0}) (FiniteCofinite.listed {2}) (FiniteCofinite.listed {0,1})) (by compare_lists)

theorem locally_finite :
    ¬ Endorelation.LocallyFinite ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Between.infinite ⊥ ⊤ FiniteCofinite.single (fun _ _ h => FiniteCofinite.single_le.mp h.le) fun n => ⟨bot_lt_iff_ne_bot.mpr (FiniteCofinite.single_ne_bot n), lt_top_iff_ne_top.mpr (FiniteCofinite.single_ne_top n)⟩

theorem rigid : ¬ Endorelation.Rigid ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  ((RelationMoves.twice (R := ((· ≤ ·) : FiniteCofinite → FiniteCofinite → Prop)) FiniteCofinite.moved FiniteCofinite.moved_moved (fun _ _ h _ k => h k) _ FiniteCofinite.moved_single).proper fun _ _ => lt_iff_le_not_ge).not_rigid

theorem circular :
    ¬ Endorelation.Circular ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  fun h => absurd (h (FiniteCofinite.listed ∅) (FiniteCofinite.listed {0}) (FiniteCofinite.listed {0,1})) (by compare_lists)

theorem confluent :
    Endorelation.Confluent ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  RelationMoves.toward (z := ⊤) fun a => (eq_or_ne a ⊤).imp id lt_top_iff_ne_top.mpr

theorem cotransitive :
    ¬ Endorelation.Cotransitive ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  fun h => absurd (h (FiniteCofinite.listed {0}) (FiniteCofinite.listed {2}) (FiniteCofinite.listed {0,1})) (by compare_lists)

theorem conversely_well_founded :
    ¬ Endorelation.ConverselyWellFounded ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  fun h => by
  obtain ⟨_, ⟨n, rfl⟩, l⟩ := h (fun s => ∃ n, s = FiniteCofinite.under n) ⟨_, 0, rfl⟩
  exact l _ ⟨n + 1, rfl⟩ (FiniteCofinite.climbs n)

theorem dense : ¬ Endorelation.Dense ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  fun h => FiniteCofinite.nothing_between (h _ _ (FiniteCofinite.listed_lt.mpr (by decide)))

theorem complete :
    ¬ Endorelation.Complete ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  fun h => absurd (h (FiniteCofinite.listed {0}) (FiniteCofinite.listed {1})) (by compare_lists)

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  fun h => absurd (h (FiniteCofinite.listed {0}) (FiniteCofinite.listed {1})) (by compare_lists)

theorem ferrers :
    ¬ Endorelation.Ferrers ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  fun h => absurd (h (FiniteCofinite.listed {0}) (FiniteCofinite.listed {0,1}) (FiniteCofinite.listed {2}) (FiniteCofinite.listed {1,2})) (by compare_lists)

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  fun h => absurd (h (FiniteCofinite.listed {0}) (FiniteCofinite.listed {0,1}) (FiniteCofinite.listed {0, 1, 2}) (FiniteCofinite.listed {3})) (by compare_lists)

theorem left_total_except :
    Endorelation.Except.LeftTotal ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) ⊤ :=
  fun _ h => ⟨⊤, lt_top_iff_ne_top.mpr h⟩

theorem right_total_except :
    Endorelation.Except.RightTotal ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) ⊥ :=
  fun _ h => ⟨⊥, bot_lt_iff_ne_bot.mpr h⟩

theorem upward_directed_except :
    Endorelation.Except.UpwardDirected ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) ⊤ :=
  fun _ _ h k => ⟨⊤, lt_top_iff_ne_top.mpr h, lt_top_iff_ne_top.mpr k⟩

theorem downward_directed_except :
    Endorelation.Except.DownwardDirected ((· < ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) ⊥ :=
  fun _ _ h k => ⟨⊥, bot_lt_iff_ne_bot.mpr h, bot_lt_iff_ne_bot.mpr k⟩

end endorelation.finite_cofinite.ssubset
