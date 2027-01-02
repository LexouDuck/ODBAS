import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sets.Opens
import Odbas
import Odbas.Between
import Odbas.Complete
import Odbas.Moves
import Odbas.OpenSets

/-! (𝒪(ℝ), ⊆) -/

namespace endorelation.open_sets.subset
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => absurd (h (OpenSets.listed {0}) (OpenSets.listed {1})) (by compare_lists)

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => absurd (h (OpenSets.listed {0}) (OpenSets.listed {1})) (by compare_lists)

theorem reflexive :
    Endorelation.Reflexive ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Bounded.Order.reflexive

theorem symmetric :
    ¬ Endorelation.Symmetric ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Bounded.Order.not_symmetric OpenSets.ne

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Bounded.Order.antiSymmetric

theorem transitive :
    Endorelation.Transitive ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Bounded.Order.transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => absurd (h (OpenSets.listed ∅) (OpenSets.listed {0}) (OpenSets.listed {0, 1})) (by compare_lists)

theorem circular :
    ¬ Endorelation.Circular ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => absurd (h (OpenSets.listed ∅) (OpenSets.listed {0}) (OpenSets.listed {0, 1})) (by compare_lists)

theorem cotransitive :
    ¬ Endorelation.Cotransitive ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => absurd (h (OpenSets.listed {0}) (OpenSets.listed {2}) (OpenSets.listed {0, 1})) (by compare_lists)

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => absurd (h (OpenSets.listed {0}) (OpenSets.listed {2}) (OpenSets.listed {0, 1})) (by compare_lists)

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Bounded.Order.not_leftUnique OpenSets.ne

theorem right_unique :
    ¬ Endorelation.RightUnique ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Bounded.Order.not_rightUnique OpenSets.ne

theorem difunctional :
    ¬ Endorelation.Difunctional ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Bounded.Order.not_difunctional OpenSets.ne

theorem locally_finite :
    ¬ Endorelation.LocallyFinite ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Between.infinite ⊥ ⊤ OpenSets.single (fun _ _ h => OpenSets.single_le.mp h.le) fun n => ⟨bot_le, le_top⟩

theorem complete :
    ¬ Endorelation.Complete ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => absurd (h (OpenSets.listed {0}) (OpenSets.listed {1})) (by compare_lists)

theorem comparable :
    ¬ Endorelation.Comparable ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => absurd (h (OpenSets.listed {0}) (OpenSets.listed {1})) (by compare_lists)

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => absurd (h (OpenSets.listed {0}) (OpenSets.listed {1})) (by compare_lists)

theorem compatible :
    ¬ Endorelation.Compatible ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Bounded.Order.not_compatible OpenSets.ne

theorem set_like :
    Endorelation.SetLike ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Endorelation.setLike _

theorem ferrers :
    ¬ Endorelation.Ferrers ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => absurd (h (OpenSets.listed {0}) (OpenSets.listed {0, 1}) (OpenSets.listed {2}) (OpenSets.listed {1, 2})) (by compare_lists)

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => absurd (h (OpenSets.listed {0}) (OpenSets.listed {0, 1}) (OpenSets.listed {0, 1, 2}) (OpenSets.listed {3})) (by compare_lists)

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  fun h => by
  obtain ⟨i, j, l, e⟩ := h OpenSets.single; exact l.ne (OpenSets.single_le.mp e)

theorem has_least :
    Endorelation.HasLeast ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Bounded.Order.hasLeast

theorem has_greatest :
    Endorelation.HasGreatest ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Bounded.Order.hasGreatest

theorem has_joins :
    Endorelation.HasJoins ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Bounded.Order.hasJoins

theorem has_meets :
    Endorelation.HasMeets ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Bounded.Order.hasMeets

theorem dedekind_complete :
    Endorelation.DedekindComplete ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Complete.le

theorem rigid :
    ¬ Endorelation.Rigid ((· ≤ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  (RelationMoves.twice (R := ((· ≤ ·) : OpenSets.Open → OpenSets.Open → Prop)) OpenSets.turned OpenSets.turned_turned (fun _ _ h _ k => h k) _ OpenSets.turned_left).not_rigid

end endorelation.open_sets.subset
