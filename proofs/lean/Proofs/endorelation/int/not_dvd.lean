import Odbas.Between
import Odbas.Endorelation
import Odbas.NearMisses
import Odbas.RelationMoves
import Proofs.endorelation.nat.not_dvd

/-! (ℤ, ∤) -/

namespace endorelation.int.not_dvd
open Odbas

theorem universal : ¬ Endorelation.Universal (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)

theorem empty : ¬ Endorelation.Empty (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)

theorem identity : ¬ Endorelation.Identity (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)

theorem anti_identity : ¬ Endorelation.AntiIdentity (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 1 0) (by decide)

theorem reflexive : ¬ Endorelation.Reflexive (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 0) (by decide)

theorem anti_reflexive : Endorelation.AntiReflexive (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun a h => h (Int.dvd_refl a)

theorem coreflexive : ¬ Endorelation.Coreflexive (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)

theorem anti_coreflexive : Endorelation.AntiCoreflexive (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun a _ h e => h (e ▸ Int.dvd_refl a)

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)

theorem symmetric : ¬ Endorelation.Symmetric (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)

theorem asymmetric : ¬ Endorelation.Asymmetric (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 2 3) (by decide)

theorem anti_symmetric : ¬ Endorelation.AntiSymmetric (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 2 3) (by decide)

theorem anti_asymmetric : Endorelation.AntiAsymmetric (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun a _ h _ e => h (e ▸ Int.dvd_refl a)

theorem transitive : ¬ Endorelation.Transitive (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 2 3 4) (by decide)

theorem anti_transitive : ¬ Endorelation.AntiTransitive (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 0 2 1) (by decide)

theorem cotransitive : Endorelation.Cotransitive (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun a b c h => by
  by_cases k : a ∣ b
  · exact .inr fun l => h (Int.dvd_trans k l)
  · exact .inl k

theorem quasi_transitive : Endorelation.QuasiTransitive (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun a b c h _ k l =>
  have k := Decidable.not_not.mp k
  have l := Decidable.not_not.mp l
  ⟨fun m => h (Int.dvd_trans m l), fun m => m (Int.dvd_trans l k)⟩

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun a b c h k =>
  have p := Decidable.not_not.mp h.1
  have q := Decidable.not_not.mp h.2
  have r := Decidable.not_not.mp k.1
  have s := Decidable.not_not.mp k.2
  ⟨fun m => m (Int.dvd_trans p r), fun m => m (Int.dvd_trans s q)⟩

theorem well_founded : ¬ Endorelation.WellFounded (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => by
  -- neither 2 nor 3 divides the other
  obtain ⟨m, rfl | rfl, l⟩ := h (fun x => x = 2 ∨ x = 3) ⟨2, .inl rfl⟩
  · exact l 3 (.inr rfl) (by decide)
  · exact l 2 (.inl rfl) (by decide)

theorem left_total : ¬ Endorelation.LeftTotal (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => (h 1).elim fun x k => k (Int.one_dvd x)

theorem right_total : ¬ Endorelation.RightTotal (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => (h 0).elim fun x k => k (Int.dvd_zero x)

theorem right_total_except :
    Endorelation.Except.RightTotal (fun a b => ¬ a ∣ b : Int → Int → Prop) 0 :=
  fun b h => ⟨0, fun k => h (Int.zero_dvd.mp k)⟩

theorem left_unique : ¬ Endorelation.LeftUnique (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 0 1 2) (by decide)

theorem right_unique : ¬ Endorelation.RightUnique (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 0 1 2) (by decide)

theorem left_euclidean : ¬ Endorelation.LeftEuclidean (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 1 0 0) (by decide)

theorem right_euclidean : ¬ Endorelation.RightEuclidean (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 0 1 1) (by decide)

theorem downward_directed :
    ¬ Endorelation.DownwardDirected (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => (h 0 0).elim fun x k => k.1 (Int.dvd_zero x)

theorem downward_directed_except :
    Endorelation.Except.DownwardDirected (fun a b => ¬ a ∣ b : Int → Int → Prop) 0 :=
  fun a b h k =>
  ⟨0, fun l => h (Int.zero_dvd.mp l), fun l => k (Int.zero_dvd.mp l)⟩

theorem upward_directed : ¬ Endorelation.UpwardDirected (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => (h 1 1).elim fun x k => k.1 (Int.one_dvd x)

theorem difunctional : ¬ Endorelation.Difunctional (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 2 3 0 2) (by decide)

theorem dense : Endorelation.Dense (fun a b => ¬ a ∣ b : Int → Int → Prop) := fun a b h => by
  have ⟨x, k, l⟩ := nat.not_dvd.dense a.natAbs b.natAbs fun k => h (Int.natAbs_dvd_natAbs.mp k)
  exact ⟨x, fun m => k (Int.natAbs_dvd_natAbs.mpr m), fun m => l (Int.natAbs_dvd_natAbs.mpr m)⟩

theorem comparable : ¬ Endorelation.Comparable (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)

theorem incomparable : ¬ Endorelation.Incomparable (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)

theorem trichotomous : ¬ Endorelation.Trichotomous (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 2 3) (by decide)

theorem ferrers : ¬ Endorelation.Ferrers (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 2 3 3 2) (by decide)

theorem semitransitive : ¬ Endorelation.Semitransitive (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 2 3 4 2) (by decide)

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (fun a b => ¬ a ∣ b : Int → Int → Prop) := fun h => by
  obtain ⟨_, _, _, k⟩ := h fun _ => 0; exact k (Int.dvd_refl 0)

theorem has_least : ¬ Endorelation.HasLeast (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => h.elim fun m k => k m (Int.dvd_refl m)

theorem has_least_except :
    Endorelation.Except.HasLeast (fun a b => ¬ a ∣ b : Int → Int → Prop) 0 :=
  ⟨0, fun a h k => h (Int.zero_dvd.mp k)⟩

theorem has_greatest : ¬ Endorelation.HasGreatest (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => h.elim fun m k => k m (Int.dvd_refl m)

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => (h (· = 0) ⟨0, rfl⟩).elim fun m k => k.2 m k.1 (Int.dvd_refl m)

theorem set_like : Endorelation.SetLike (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  Endorelation.setLike _

theorem complete : ¬ Endorelation.Complete (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 1 (-1)) (by decide)

theorem locally_finite : ¬ Endorelation.LocallyFinite (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  Between.infinite 2 1 (fun n : ℕ => (2 * n + 3 : ℤ)) (fun m n h => by have h : (2 * m + 3 : ℤ) = 2 * n + 3 := h; omega) fun n =>
    ⟨by omega, fun h => by have := Int.le_of_dvd one_pos h; omega⟩

theorem rigid : ¬ Endorelation.Rigid (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  (RelationMoves.dvd_opposite (A := Int) (a := 1) (by norm_num)).compl.not_rigid

theorem confluent : ¬ Endorelation.Confluent (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  RelationMoves.stuck (a := 0) (b := 1) (c := -1) (by decide) (by decide) (by decide) (fun x h => h (one_dvd x)) (fun x h => h (Int.neg_dvd.mpr (one_dvd x)))

theorem circular : ¬ Endorelation.Circular (fun a b => ¬ a ∣ b : Int → Int → Prop) :=
  fun h => absurd (h 2 3 2 (by decide) (by decide)) (by decide)

end endorelation.int.not_dvd
