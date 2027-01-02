import Odbas
import Odbas.Between
import Odbas.Complete
import Odbas.RelationMoves
import Proofs.endorelation.nat.dvd

/-! (ℤ, ∣) -/

namespace endorelation.int.dvd
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem empty : ¬ Empty ((· ∣ ·) : Int → Int → Prop) := fun h => absurd (h 0 0) (by decide)
theorem identity : ¬ Identity ((· ∣ ·) : Int → Int → Prop) := fun h => absurd (h 1 0) (by decide)
theorem anti_identity : ¬ AntiIdentity ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem anti_reflexive : ¬ AntiReflexive ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0) (by decide)
theorem coreflexive : ¬ Coreflexive ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 1 0) (by decide)
theorem anti_coreflexive : ¬ AntiCoreflexive ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem symmetric : ¬ Endorelation.Symmetric ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 1 0) (by decide)
theorem asymmetric : ¬ Endorelation.Asymmetric ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem anti_asymmetric : ¬ AntiAsymmetric ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem anti_transitive : ¬ AntiTransitive ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0 0) (by decide)
theorem left_unique : ¬ LeftUnique ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0 1) (by decide)
theorem right_unique : ¬ RightUnique ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 1 0 1) (by decide)
theorem left_euclidean : ¬ LeftEuclidean ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0 1) (by decide)
theorem right_euclidean : ¬ RightEuclidean ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 1 0 1) (by decide)
theorem incomparable : ¬ Incomparable ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem trichotomous : ¬ Trichotomous ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)

theorem reflexive : Endorelation.Reflexive ((· ∣ ·) : Int → Int → Prop) := Int.dvd_refl

theorem transitive : Endorelation.Transitive ((· ∣ ·) : Int → Int → Prop) := fun _ _ _ => Int.dvd_trans

theorem anti_symmetric : ¬ AntiSymmetric ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 1 (-1)) (by decide)

theorem cotransitive : ¬ Cotransitive ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 2 3 2) (by decide)

theorem transitivity_of_incomparability : ¬ TransitivityOfIncomparability ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 2 3 4) (by decide)

theorem complete : ¬ Complete ((· ∣ ·) : Int → Int → Prop) := fun h => absurd (h 2 3) (by decide)

theorem has_least : HasLeast ((· ∣ ·) : Int → Int → Prop) := ⟨1, Int.one_dvd⟩

theorem has_greatest : HasGreatest ((· ∣ ·) : Int → Int → Prop) := ⟨0, Int.dvd_zero⟩

theorem downward_directed : DownwardDirected ((· ∣ ·) : Int → Int → Prop) :=
  fun a b => ⟨1, Int.one_dvd a, Int.one_dvd b⟩
theorem ferrers : ¬ Ferrers ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 2 2 3 3 (by decide) (by decide)) (by decide)
theorem semitransitive : ¬ Semitransitive ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 2 2 2 3 (by decide) (by decide)) (by decide)
theorem difunctional : ¬ Difunctional ((· ∣ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0 1 1) (by decide)

theorem has_increasing_pair : ¬ HasIncreasingPair ((· ∣ ·) : Int → Int → Prop) := fun h =>
  nat.dvd.has_increasing_pair fun x => by
    obtain ⟨i, j, l, k⟩ := h fun i => x i
    exact ⟨i, j, l, Int.natCast_dvd_natCast.mp k⟩

theorem set_like : Endorelation.SetLike ((· ∣ ·) : Int → Int → Prop) := Endorelation.setLike _

-- Not proved here, though the rules may settle it: left-quasi-reflexive, right-quasi-reflexive, quasi-transitive, well-founded, left-total, right-total, dense, comparable, has-increasing-pair, subsets-have-least

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ∣ ·) : Int → Int → Prop) :=
  Between.infinite 1 0 (Nat.cast : ℕ → ℤ) Nat.cast_injective fun n => ⟨one_dvd _, dvd_zero _⟩

theorem dedekind_complete : Endorelation.DedekindComplete ((· ∣ ·) : Int → Int → Prop) :=
  Complete.dvd

theorem rigid : ¬ Endorelation.Rigid ((· ∣ ·) : Int → Int → Prop) :=
  (RelationMoves.dvd_opposite (A := Int) (a := 1) (by norm_num)).not_rigid

theorem has_joins : Endorelation.HasJoins ((· ∣ ·) : Int → Int → Prop) :=
  RelationMoves.joins

theorem has_meets : Endorelation.HasMeets ((· ∣ ·) : Int → Int → Prop) :=
  RelationMoves.meets

end endorelation.int.dvd
