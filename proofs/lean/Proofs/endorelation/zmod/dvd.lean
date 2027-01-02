import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Tauto
import Odbas.Between
import Odbas.Complete
import Odbas.Endorelation
import Odbas.RelationMoves

/-! (ℤ/nℤ, ∣) -/

namespace endorelation.zmod.dvd
open Odbas

private instance (n : ℕ) [NeZero n] : DecidableRel (· ∣ · : ZMod n → ZMod n → Prop) := fun a b =>
  inferInstanceAs (Decidable (∃ c, b = a * c))

theorem universal :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Universal ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 0 1) (by decide)

theorem empty : ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Empty ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ h => h 0 0 (dvd_refl 0)

theorem identity :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Identity ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 1 0) (by decide)

theorem anti_identity :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiIdentity ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ h => (h 0 0).mp (dvd_refl 0) rfl

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Reflexive ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => dvd_refl

theorem anti_reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiReflexive ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ h => h 0 (dvd_refl 0)

theorem coreflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Coreflexive ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 1 0) (by decide)

theorem anti_coreflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiCoreflexive ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ h => h 0 0 (dvd_refl 0) rfl

theorem left_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftQuasiReflexive ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => fun a _ _ => dvd_refl a

theorem right_quasi_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightQuasiReflexive ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => fun _ b _ => dvd_refl b

theorem symmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Symmetric ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 1 0) (by decide)

theorem asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Asymmetric ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ h => h 0 0 (dvd_refl 0) (dvd_refl 0)

theorem anti_symmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.AntiSymmetric ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 3 1 2) (by decide)

theorem anti_asymmetric :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiAsymmetric ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ h => h 0 0 (dvd_refl 0) (dvd_refl 0) rfl

theorem transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Transitive ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => fun _ _ _ => dvd_trans

theorem anti_transitive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.AntiTransitive ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ h => h 0 0 0 (dvd_refl 0) (dvd_refl 0) (dvd_refl 0)

theorem cotransitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Cotransitive ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 6 2 3 2) (by decide)

theorem quasi_transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.QuasiTransitive ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => fun _ _ _ h k l _ =>
  ⟨dvd_trans h k, fun m => l (dvd_trans k m)⟩

theorem transitivity_of_incomparability :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.TransitivityOfIncomparability ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 6 2 3 4) (by decide)

theorem well_founded :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.WellFounded ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ h => (h (fun _ => True) ⟨0, trivial⟩).elim fun m k =>
  k.2 m trivial (dvd_refl m)

theorem left_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.LeftTotal ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => fun a => ⟨a, dvd_refl a⟩

theorem right_total :
    ∀ (n : ℕ) [NeZero n], Endorelation.RightTotal ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => fun a => ⟨a, dvd_refl a⟩

theorem left_unique :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftUnique ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 0 0 1) (by decide)

theorem right_unique :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightUnique ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 1 0 1) (by decide)

theorem left_euclidean :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftEuclidean ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 0 0 1) (by decide)

theorem right_euclidean :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightEuclidean ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 1 0 1) (by decide)

theorem downward_directed :
    ∀ (n : ℕ) [NeZero n], Endorelation.DownwardDirected ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => fun a b => ⟨1, one_dvd a, one_dvd b⟩

theorem upward_directed :
    ∀ (n : ℕ) [NeZero n], Endorelation.UpwardDirected ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => fun a b => ⟨0, dvd_zero a, dvd_zero b⟩

theorem difunctional :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Difunctional ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 0 0 1 1) (by decide)

theorem dense : ∀ (n : ℕ) [NeZero n], Endorelation.Dense ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => fun a _ h => ⟨a, dvd_refl a, h⟩

theorem complete :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Complete ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 6 2 3) (by decide)

theorem comparable :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Comparable ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 6 2 3) (by decide)

theorem incomparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Incomparable ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ h => h 0 0 (.inl (dvd_refl 0))

theorem trichotomous :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Trichotomous ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ h => by
  have := dvd_refl (0 : ZMod n); rcases h 0 0 with k | k | k <;> tauto

theorem ferrers :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Ferrers ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 6 2 2 3 3) (by decide)

theorem semitransitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Semitransitive ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 6 2 2 2 3) (by decide)

theorem has_increasing_pair :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasIncreasingPair ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => fun x => by
  -- the same remainder comes back
  obtain ⟨i, j, h, e⟩ := Finite.exists_ne_map_eq_of_infinite x
  rcases h.lt_or_gt with h | h
  exacts [⟨i, j, h, e ▸ dvd_refl _⟩, ⟨j, i, h, e ▸ dvd_refl _⟩]

theorem has_least :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasLeast ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => ⟨1, one_dvd⟩

theorem has_greatest :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasGreatest ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => ⟨0, dvd_zero⟩

theorem subsets_have_least :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.SubsetsHaveLeast ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => by
  obtain ⟨m, k, l⟩ := h 6 (fun x => x = 2 ∨ x = 3) ⟨2, .inl rfl⟩
  have := l 2 (.inl rfl); have := l 3 (.inr rfl); revert k this; revert this; revert m; decide

theorem set_like : ∀ (n : ℕ) [NeZero n], Endorelation.SetLike ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Endorelation.setLike _

theorem many_to_many :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.ManyToMany ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => (h 1).1 (by unfold Endorelation.LeftUnique; decide)

theorem locally_finite :
    ∀ (n : ℕ) [NeZero n], Endorelation.LocallyFinite ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => Between.finite

theorem dedekind_complete :
    ∀ (n : ℕ) [NeZero n], Endorelation.DedekindComplete ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ =>
    have : IsPrincipalIdealRing (ZMod n) := .of_surjective (Int.castRingHom (ZMod n)) ZMod.intCast_surjective
    Complete.dvd

theorem rigid : ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Rigid ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun h => (RelationMoves.dvd_opposite (A := ZMod 3) (a := 1) (by decide)).not_rigid (h 3)

theorem has_joins : ∀ (n : ℕ) [NeZero n], Endorelation.HasJoins ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => RelationMoves.joins

theorem has_meets : ∀ (n : ℕ) [NeZero n], Endorelation.HasMeets ((· ∣ ·) : ZMod n → ZMod n → Prop) :=
  fun n _ => RelationMoves.meets

end endorelation.zmod.dvd
