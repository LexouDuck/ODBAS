import Odbas
import Odbas.Between
import Odbas.Complete
import Odbas.FiniteCofinite
import Odbas.FiniteCofiniteFacts
import Odbas.Moves

/-! (FC(ℕ), ⊆) -/

namespace endorelation.finite_cofinite.subset
open Odbas

theorem reflexive :
    Endorelation.Reflexive ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Bounded.Order.reflexive

theorem symmetric :
    ¬ Endorelation.Symmetric ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Bounded.Order.not_symmetric FiniteCofinite.ne

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Bounded.Order.antiSymmetric

theorem transitive :
    Endorelation.Transitive ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Bounded.Order.transitive

theorem cotransitive :
    ¬ Endorelation.Cotransitive ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Bounded.Order.not_cotransitive FiniteCofinite.zero_one FiniteCofinite.one_zero

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Bounded.Order.not_leftUnique FiniteCofinite.ne

theorem right_unique :
    ¬ Endorelation.RightUnique ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Bounded.Order.not_rightUnique FiniteCofinite.ne

theorem difunctional :
    ¬ Endorelation.Difunctional ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Bounded.Order.not_difunctional FiniteCofinite.ne

theorem comparable :
    ¬ Endorelation.Comparable ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Bounded.Order.not_comparable FiniteCofinite.zero_one FiniteCofinite.one_zero

theorem compatible :
    ¬ Endorelation.Compatible ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Bounded.Order.not_compatible FiniteCofinite.ne

theorem set_like :
    Endorelation.SetLike ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Endorelation.setLike _

theorem ferrers :
    ¬ Endorelation.Ferrers ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Bounded.Order.not_ferrers FiniteCofinite.zero_one FiniteCofinite.one_zero

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Bounded.Order.not_semitransitive FiniteCofinite.zero_one FiniteCofinite.one_zero

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  fun h => by
  obtain ⟨i, j, l, e⟩ := h FiniteCofinite.single; exact l.ne (FiniteCofinite.single_le.mp e)

theorem has_least :
    Endorelation.HasLeast ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Bounded.Order.hasLeast

theorem has_greatest :
    Endorelation.HasGreatest ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Bounded.Order.hasGreatest

theorem has_joins :
    Endorelation.HasJoins ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Bounded.Order.hasJoins

theorem has_meets :
    Endorelation.HasMeets ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Bounded.Order.hasMeets

theorem dedekind_complete :
    ¬ Endorelation.DedekindComplete ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  FiniteCofinite.not_complete

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  fun h => absurd (h (FiniteCofinite.listed {0}) (FiniteCofinite.listed {2}) (FiniteCofinite.listed {0,1})) (by compare_lists)

theorem locally_finite :
    ¬ Endorelation.LocallyFinite ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  Between.infinite ⊥ ⊤ FiniteCofinite.single (fun _ _ h => FiniteCofinite.single_le.mp h.le) fun n => ⟨bot_le, le_top⟩

theorem rigid : ¬ Endorelation.Rigid ((· ≤ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Prop) :=
  (RelationMoves.twice (R := ((· ≤ ·) : FiniteCofinite → FiniteCofinite → Prop)) FiniteCofinite.moved FiniteCofinite.moved_moved (fun _ _ h _ k => h k) _ FiniteCofinite.moved_single).not_rigid

end endorelation.finite_cofinite.subset
