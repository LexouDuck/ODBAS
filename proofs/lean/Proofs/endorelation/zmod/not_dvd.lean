import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Odbas.Between
import Odbas.Endorelation
import Odbas.Moves
import Odbas.NearMisses
import Odbas.RelationMoves

/-! (ℤ/nℤ, ∤) -/

namespace endorelation.zmod.not_dvd
open Odbas

private instance (n : ℕ) [NeZero n] : DecidableRel (· ∣ · : ZMod n → ZMod n → Prop) := fun a b =>
  inferInstanceAs (Decidable (∃ c, b = a * c))

theorem universal :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Universal (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ h => h 0 0 (dvd_refl 0)

theorem empty :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Empty (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 0 1) (by decide)

theorem identity :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Identity (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ h => (h 0 0).mpr rfl (dvd_refl 0)

theorem anti_identity :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.AntiIdentity (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 1 0) (by decide)

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Reflexive (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ h => h 0 (dvd_refl 0)

theorem anti_reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiReflexive (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ => fun a h => h (dvd_refl a)

theorem coreflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Coreflexive (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 0 1) (by decide)

theorem anti_coreflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiCoreflexive (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ => fun a _ h e => h (e ▸ dvd_refl a)

theorem left_quasi_reflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftQuasiReflexive (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 0 1) (by decide)

theorem right_quasi_reflexive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightQuasiReflexive (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 0 1) (by decide)

theorem symmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Symmetric (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 0 1) (by decide)

theorem asymmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Asymmetric (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 6 2 3) (by decide)

theorem anti_symmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.AntiSymmetric (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 6 2 3) (by decide)

theorem anti_asymmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiAsymmetric (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ => fun a _ h _ e => h (e ▸ dvd_refl a)

theorem transitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Transitive (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 6 2 3 4) (by decide)

theorem anti_transitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.AntiTransitive (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 4 0 2 1) (by decide)

theorem cotransitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Cotransitive (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ => fun a b c h => by
  by_contra k; push Not at k; exact h (dvd_trans k.1 k.2)

theorem quasi_transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.QuasiTransitive (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ => fun a b c h _ k l => by
  rw [not_not] at k l; exact ⟨fun m => h (dvd_trans m l), not_not.mpr (dvd_trans l k)⟩

theorem transitivity_of_incomparability :
    ∀ (n : ℕ) [NeZero n], Endorelation.TransitivityOfIncomparability (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ => fun a b c h k => by
  simp only [not_not] at *; exact ⟨dvd_trans h.1 k.1, dvd_trans k.2 h.2⟩

theorem well_founded :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.WellFounded (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => by
  obtain ⟨m, k, l⟩ := h 6 (fun x => x = 2 ∨ x = 3) ⟨2, .inl rfl⟩
  have := l 2 (.inl rfl); have := l 3 (.inr rfl); revert k this; revert this; revert m; decide

theorem left_total :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.LeftTotal (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ h => (h 1).elim fun x k => k (one_dvd x)

theorem right_total :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.RightTotal (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ h => (h 0).elim fun x k => k (dvd_zero x)

theorem right_total_except :
    ∀ (n : ℕ) [NeZero n], Endorelation.Except.RightTotal (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) 0 :=
  fun n _ b h => ⟨0, fun k => h (zero_dvd_iff.mp k)⟩

theorem left_unique :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftUnique (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 4 0 1 2) (by decide)

theorem right_unique :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightUnique (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 3 0 1 2) (by decide)

theorem left_euclidean :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftEuclidean (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 1 0 0) (by decide)

theorem right_euclidean :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightEuclidean (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 0 1 1) (by decide)

theorem downward_directed :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.DownwardDirected (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ h => (h 0 0).elim fun x k => k.1 (dvd_zero x)

theorem downward_directed_except :
    ∀ (n : ℕ) [NeZero n], Endorelation.Except.DownwardDirected (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) 0 :=
  fun n _ a b h k =>
  ⟨0, fun l => h (zero_dvd_iff.mp l), fun l => k (zero_dvd_iff.mp l)⟩

theorem upward_directed :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.UpwardDirected (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ h => (h 1 1).elim fun x k => k.1 (one_dvd x)

theorem difunctional :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Difunctional (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 6 2 3 0 2) (by decide)

theorem dense :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Dense (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 0 1) (by decide)

theorem complete :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Complete (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 3 1 2) (by decide)

theorem comparable :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.Comparable (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ h => (h 0 0).elim (· (dvd_refl 0)) (· (dvd_refl 0))

theorem incomparable :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Incomparable (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 2 0 1) (by decide)

theorem trichotomous :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Trichotomous (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 3 1 2) (by decide)

theorem ferrers :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Ferrers (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 6 2 3 3 2) (by decide)

theorem semitransitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Semitransitive (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => absurd (h 6 2 3 4 2) (by decide)

theorem has_increasing_pair :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasIncreasingPair (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ h => by
  obtain ⟨_, _, _, k⟩ := h fun _ => 0; exact k (dvd_refl 0)

theorem has_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasLeast (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ h => h.elim fun m k => k m (dvd_refl m)

theorem has_least_except :
    ∀ (n : ℕ) [NeZero n], Endorelation.Except.HasLeast (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) 0 :=
  fun n _ => ⟨0, fun a h k => h (zero_dvd_iff.mp k)⟩

theorem has_greatest :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.HasGreatest (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ h => h.elim fun m k => k m (dvd_refl m)

theorem subsets_have_least :
    ∀ (n : ℕ) [NeZero n], ¬ Endorelation.SubsetsHaveLeast (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ h => (h (· = 0) ⟨0, rfl⟩).elim fun m k => k.2 m k.1 (dvd_refl m)

theorem set_like :
    ∀ (n : ℕ) [NeZero n], Endorelation.SetLike (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ => Endorelation.setLike _

theorem many_to_many :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.ManyToMany (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => (h 1).1 (by unfold Endorelation.LeftUnique; decide)

theorem locally_finite :
    ∀ (n : ℕ) [NeZero n], Endorelation.LocallyFinite (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun n _ => Between.finite

theorem homogeneous :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Homogeneous (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => Moves.not_of_last (S := ZMod 2) (a := 0) (b := 1) (c := 1) (by simp) (by simp) (h 2)

theorem rigid :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Rigid (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => (RelationMoves.dvd_opposite (A := ZMod 3) (a := 1) (by decide)).compl.not_rigid (h 3)

theorem confluent :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Confluent (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => RelationMoves.stuck (a := (0 : ZMod 3)) (b := 1) (c := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (h 3)

theorem circular :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Circular (fun a b => ¬ a ∣ b : ZMod n → ZMod n → Prop) :=
  fun h => h 6 2 3 2 (by decide) (by decide) (by decide)

end endorelation.zmod.not_dvd
