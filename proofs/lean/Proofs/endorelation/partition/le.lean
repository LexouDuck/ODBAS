import Odbas.Between
import Odbas.Complete
import Odbas.Partitions
import Odbas.RelationMoves
import Odbas.Sizes

/-! (Part(X), ≤) -/

namespace endorelation.partition.le
open Odbas

open Partitions

theorem reflexive : ∀ (X : Type), Endorelation.Reflexive ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun _ => Bounded.Order.reflexive

theorem anti_symmetric :
    ∀ (X : Type), Endorelation.AntiSymmetric ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun _ => Bounded.Order.antiSymmetric

theorem transitive :
    ∀ (X : Type), Endorelation.Transitive ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun _ => Bounded.Order.transitive

theorem has_least : ∀ (X : Type), Endorelation.HasLeast ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun _ => Bounded.Order.hasLeast

theorem has_greatest :
    ∀ (X : Type), Endorelation.HasGreatest ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun _ => Bounded.Order.hasGreatest

theorem has_increasing_pair :
    ¬ ∀ (X : Type), Endorelation.HasIncreasingPair ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun h => by
  obtain ⟨i, j, l, k⟩ := h ℕ with_zero
  exact l.ne (with_zero_le k)

theorem set_like : ∀ (X : Type), Endorelation.SetLike ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun _ => Endorelation.setLike _

theorem symmetric :
    ¬ ∀ (X : Type), Endorelation.Symmetric ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Bounded.Order.not_symmetric bool_ne (h Bool)

theorem left_unique :
    ¬ ∀ (X : Type), Endorelation.LeftUnique ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Bounded.Order.not_leftUnique bool_ne (h Bool)

theorem right_unique :
    ¬ ∀ (X : Type), Endorelation.RightUnique ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Bounded.Order.not_rightUnique bool_ne (h Bool)

theorem difunctional :
    ¬ ∀ (X : Type), Endorelation.Difunctional ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Bounded.Order.not_difunctional bool_ne (h Bool)

theorem compatible :
    ¬ ∀ (X : Type), Endorelation.Compatible ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Bounded.Order.not_compatible bool_ne (h Bool)

theorem comparable :
    ¬ ∀ (X : Type), Endorelation.Comparable ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Bounded.Order.not_comparable ab ba (h _)

theorem cotransitive :
    ¬ ∀ (X : Type), Endorelation.Cotransitive ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Bounded.Order.not_cotransitive ab ba (h _)

theorem ferrers : ¬ ∀ (X : Type), Endorelation.Ferrers ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Bounded.Order.not_ferrers ab ba (h _)

theorem semitransitive :
    ¬ ∀ (X : Type), Endorelation.Semitransitive ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Bounded.Order.not_semitransitive ab ba (h _)

theorem transitivity_of_incomparability :
    ¬ ∀ (X : Type), Endorelation.TransitivityOfIncomparability ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Bounded.Order.not_transitivityOfIncomparability pr rp pq rq qr (h _)

theorem locally_finite :
    ¬ ∀ (X : Type), Endorelation.LocallyFinite ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun h => Between.infinite (S := Setoid ℕ) ⊥ ⊤ Partitions.with_zero (fun _ _ h => Partitions.with_zero_le h.le)
    (fun _ => ⟨bot_le, le_top⟩) (h ℕ)

theorem dedekind_complete :
    ∀ (X : Type), Endorelation.DedekindComplete ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun _ => Complete.le

theorem rigid : ¬ ∀ (X : Type), Endorelation.Rigid ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun h => RelationMoves.partitions.not_rigid (h (Fin 3))

theorem has_joins : ∀ (X : Type), Endorelation.HasJoins ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun X a b => ⟨a ⊔ b, le_sup_left, le_sup_right, fun _ => sup_le⟩

theorem has_meets : ∀ (X : Type), Endorelation.HasMeets ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun X a b => ⟨a ⊓ b, inf_le_left, inf_le_right, fun _ => le_inf⟩

theorem many_to_many :
    ¬ ∀ (X : Type), Endorelation.ManyToMany ((· ≤ ·) : Setoid X → Setoid X → Prop) :=
  fun h => (h Empty).1 fun _ _ _ _ _ => Setoid.ext fun x => x.elim

end endorelation.partition.le
