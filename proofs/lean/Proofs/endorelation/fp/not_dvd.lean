import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Odbas.Divisibility
import Odbas.Moves
import Odbas.NearMisses
import Odbas.RelationMoves

/-! (𝔽ₚ, ∤) -/

namespace endorelation.fp.not_dvd
open Odbas

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
private theorem d (p : ℕ) [Fact p.Prime] : Divisibility.Fails (fun a b : ZMod p => ¬ a ∣ b) 0 := Divisibility.divides.not
private theorem two : ∃ u v : ZMod 3, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := ⟨1, 2, by decide⟩

theorem universal :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Universal (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_universal

theorem empty :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Empty (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_empty

theorem empty_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.Empty (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (d p).empty_except

theorem identity :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Identity (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_identity

theorem anti_identity :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.AntiIdentity (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_anti_identity

theorem reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Reflexive (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_reflexive

theorem anti_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiReflexive (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).anti_reflexive

theorem coreflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Coreflexive (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_coreflexive

theorem coreflexive_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.Coreflexive (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (d p).coreflexive_except

theorem anti_coreflexive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiCoreflexive (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LeftQuasiReflexive (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_left_quasi_reflexive

theorem left_quasi_reflexive_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.LeftQuasiReflexive (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (d p).left_quasi_reflexive_except

theorem right_quasi_reflexive :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.RightQuasiReflexive (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_right_quasi_reflexive

theorem right_quasi_reflexive_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.RightQuasiReflexive (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (d p).right_quasi_reflexive_except

theorem symmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Symmetric (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_symmetric

theorem symmetric_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.Symmetric (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (d p).symmetric_except

theorem asymmetric :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Asymmetric (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).asymmetric

theorem anti_symmetric :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiSymmetric (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).anti_symmetric

theorem anti_asymmetric :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiAsymmetric (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).anti_asymmetric

theorem transitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Transitive (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).transitive

theorem anti_transitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.AntiTransitive (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).anti_transitive

theorem quasi_transitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.QuasiTransitive (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).quasi_transitive

theorem well_founded :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.WellFounded (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).well_founded

theorem left_total :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LeftTotal (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_left_total

theorem right_total :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.RightTotal (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_right_total

theorem right_total_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.RightTotal (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (d p).right_total_except

theorem left_unique :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.LeftUnique (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).left_unique

theorem right_unique :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.RightUnique (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun h => (d 3).not_right_unique two (h 3)

theorem left_euclidean :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.LeftEuclidean (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_left_euclidean

theorem left_euclidean_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.LeftEuclidean (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (d p).left_euclidean_except

theorem right_euclidean :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.RightEuclidean (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_right_euclidean

theorem right_euclidean_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.RightEuclidean (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (d p).right_euclidean_except

theorem difunctional :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Difunctional (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).difunctional

theorem dense :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Dense (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_dense

theorem dense_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.Dense (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (d p).dense_except

theorem comparable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Comparable (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_comparable

theorem incomparable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.Incomparable (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_incomparable

theorem incomparable_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.Incomparable (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (d p).incomparable_except

theorem has_increasing_pair :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasIncreasingPair (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_has_increasing_pair

theorem has_least :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasLeast (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_has_least

theorem has_least_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.HasLeast (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (d p).has_least_except

theorem has_greatest :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.HasGreatest (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_has_greatest

theorem subsets_have_least :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.SubsetsHaveLeast (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_subsets_have_least

theorem cotransitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Cotransitive (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).cotransitive

theorem complete :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.Complete (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun h => (d 3).not_complete two (h 3)

theorem transitivity_of_incomparability :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.TransitivityOfIncomparability (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).transitivity_of_incomparability

theorem trichotomous :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.Trichotomous (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun h => (d 3).not_trichotomous two (h 3)

theorem ferrers :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Ferrers (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).ferrers

theorem semitransitive :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Semitransitive (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).semitransitive

theorem upward_directed :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.UpwardDirected (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_upward_directed

theorem downward_directed :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Endorelation.DownwardDirected (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => (d p).not_downward_directed

theorem downward_directed_except :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Except.DownwardDirected (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) 0 :=
  fun p _ => (d p).downward_directed_except

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem one_to_many :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.OneToMany (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) := fun h =>
  (h 2).2 fun a b c k l => by
    -- only 1 is not 0
    have one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    rw [one b (((d 2).iff a b).mp k).2, one c (((d 2).iff a c).mp l).2]

theorem set_like :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.SetLike (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => Endorelation.setLike _

theorem homogeneous :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.Homogeneous (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun h => Moves.not_of_last (S := ZMod 2) (a := 0) (b := 1) (c := 1) (by simp) (by simp) (h 2)

theorem conversely_well_founded :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.ConverselyWellFounded (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ => RelationMoves.one_step (fun a b c h k => by
    have a0 : a = 0 := by by_contra n; exact h (isUnit_iff_ne_zero.mpr n).dvd
    have b0 : b = 0 := by by_contra n; exact k (isUnit_iff_ne_zero.mpr n).dvd
    exact h (by rw [a0, b0]))

theorem circular :
    ∀ (p : ℕ) [Fact p.Prime], Endorelation.Circular (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun p _ a b c h k => by
    have a0 : a = 0 := by by_contra n; exact h (isUnit_iff_ne_zero.mpr n).dvd
    have b0 : b = 0 := by by_contra n; exact k (isUnit_iff_ne_zero.mpr n).dvd
    exact absurd (by rw [a0, b0]) h

theorem rigid :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.Rigid (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun h => (RelationMoves.dvd_opposite (A := ZMod 3) (a := 1) (by decide)).compl.not_rigid (@h 3 ⟨Nat.prime_three⟩)

theorem confluent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Endorelation.Confluent (fun a b => ¬ a ∣ b : ZMod p → ZMod p → Prop) :=
  fun h => RelationMoves.stuck (a := (0 : ZMod 3)) (b := 1) (c := 2) (fun h => absurd (zero_dvd_iff.mp h) (by decide)) (fun h => absurd (zero_dvd_iff.mp h) (by decide))
    (by decide) (fun x h => h (one_dvd x)) (fun x h => h ⟨2 * x, by rw [← mul_assoc]; exact (one_mul x).symm⟩) (@h 3 ⟨Nat.prime_three⟩)

end endorelation.fp.not_dvd
