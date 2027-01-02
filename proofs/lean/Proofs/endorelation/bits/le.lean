import Odbas
import Odbas.Between
import Odbas.BitFacts
import Odbas.Bits
import Odbas.Complete
import Odbas.Moves
import Odbas.RelationMoves
import Odbas.Relations

/-! (𝔹ⁿ, ≤) -/

namespace endorelation.bits.le
open Odbas

theorem universal :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Universal (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem empty :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Empty (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem identity :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Identity (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem anti_identity :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.AntiIdentity (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Reflexive (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Bounded.Order.reflexive

theorem anti_reflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.AntiReflexive (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem coreflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Coreflexive (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem anti_coreflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.AntiCoreflexive (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem symmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Symmetric (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Bounded.Order.not_symmetric Bits.ne

theorem asymmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Asymmetric (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem anti_symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiSymmetric (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Bounded.Order.antiSymmetric

theorem anti_asymmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.AntiAsymmetric (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Transitive (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Bounded.Order.transitive

theorem anti_transitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.AntiTransitive (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem circular :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Circular (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem cotransitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Cotransitive (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem transitivity_of_incomparability :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.TransitivityOfIncomparability (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem left_unique :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.LeftUnique (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Bounded.Order.not_leftUnique Bits.ne

theorem right_unique :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.RightUnique (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Bounded.Order.not_rightUnique Bits.ne

theorem left_euclidean :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftEuclidean (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem right_euclidean :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightEuclidean (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem difunctional :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Difunctional (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Bounded.Order.not_difunctional Bits.ne

theorem locally_finite :
    ∀ (n : ℕ) [NeZero n], Endorelation.LocallyFinite (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Between.finite

theorem complete :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Complete (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem comparable :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Comparable (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem incomparable :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Incomparable (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem trichotomous :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Trichotomous (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem compatible :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Compatible (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Bounded.Order.not_compatible Bits.ne

theorem set_like :
    ∀ (n : ℕ) [NeZero n], Endorelation.SetLike (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Endorelation.setLike _

theorem ferrers :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Ferrers (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem semitransitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Semitransitive (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => absurd (h 2) (by decide)

theorem has_increasing_pair :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasIncreasingPair (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Bounded.Order.hasIncreasingPair

theorem has_least :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasLeast (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Bounded.Order.hasLeast

theorem has_greatest :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasGreatest (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Bounded.Order.hasGreatest

theorem has_joins :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasJoins (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Bounded.Order.hasJoins

theorem has_meets :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasMeets (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Bounded.Order.hasMeets

theorem dedekind_complete :
    ∀ (n : ℕ) [NeZero n], Endorelation.DedekindComplete (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun n _ => Complete.of_sup (Bits.each Bool.or) (fun a => le_refl (α := Bits n) a) (fun _ _ _ => le_trans (α := Bits n)) (fun a b => le_sup_left (α := Bits n)) (fun a b => le_sup_right (α := Bits n)) fun _ _ _ => sup_le (α := Bits n)

theorem rigid :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Rigid (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun h => (RelationMoves.twice Bits.flip Bits.flip_flip (fun _ _ k i => k (1 - i)) (fun i => i = 0) (by decide)).not_rigid (h 2)

theorem many_to_many :
    ∀ (n : ℕ) [NeZero n], Endorelation.ManyToMany (Odbas.Bits.le : Odbas.Bits n → Odbas.Bits n → Prop) :=
  fun _ _ => ⟨Bounded.Order.not_leftUnique Bits.ne, Bounded.Order.not_rightUnique Bits.ne⟩

end endorelation.bits.le
