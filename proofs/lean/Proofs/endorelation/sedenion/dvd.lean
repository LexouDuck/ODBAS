import Mathlib.Tactic.Tauto
import Odbas.Between
import Odbas.RelationMoves
import Odbas.Sizes
import Odbas.ZeroDivisors

/-! (𝕊, ∣) -/

namespace endorelation.sedenion.dvd
open Odbas Odbas.Sedenion

theorem universal :
    ¬ Endorelation.Universal (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => not_zero_divides_one (h 0 1)

theorem empty :
    ¬ Endorelation.Empty (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h 0 0 (divides_refl 0)

theorem identity :
    ¬ Endorelation.Identity (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => one_ne_zero ((h 1 0).mp (divides_zero 1))

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h 0 0).mp (divides_refl 0) rfl

theorem reflexive :
    Endorelation.Reflexive (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  divides_refl

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h 0 (divides_refl 0)

theorem coreflexive :
    ¬ Endorelation.Coreflexive (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => one_ne_zero (h 1 0 (divides_zero 1))

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h 0 0 (divides_refl 0) rfl

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun a _ _ => divides_refl a

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun _ b _ => divides_refl b

theorem symmetric :
    ¬ Endorelation.Symmetric (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => not_zero_divides_one (h 1 0 (divides_zero 1))

theorem asymmetric :
    ¬ Endorelation.Asymmetric (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h 0 0 (divides_refl 0) (divides_refl 0)

theorem anti_symmetric :
    ¬ Endorelation.AntiSymmetric (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => y_ne_one (h y 1 (divides_one y_ne) (one_divides y))

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h 0 0 (divides_refl 0) (divides_refl 0) rfl

theorem transitive :
    ¬ Endorelation.Transitive (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => y_not_z (h y 1 z (divides_one y_ne) (one_divides z))

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h 0 0 0 (divides_refl 0) (divides_refl 0) (divides_refl 0)

theorem cotransitive :
    ¬ Endorelation.Cotransitive (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h y z y (divides_refl y)).elim y_not_z z_not_y

theorem quasi_transitive :
    ¬ Endorelation.QuasiTransitive (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h u y v u_y y_v y_not_u v_not_y).2 v_u

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h y z y ⟨y_not_z, z_not_y⟩ ⟨z_not_y, y_not_z⟩).1 (divides_refl y)

theorem well_founded :
    ¬ Endorelation.WellFounded (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h (fun _ => True) ⟨0, trivial⟩).elim fun m k =>
  k.2 m trivial (divides_refl m)

theorem left_total :
    Endorelation.LeftTotal (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun a => ⟨a, divides_refl a⟩

theorem right_total :
    Endorelation.RightTotal (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun a => ⟨a, divides_refl a⟩

theorem left_unique :
    ¬ Endorelation.LeftUnique (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => one_ne_zero (h 1 0 0 (divides_zero 1) (divides_refl 0))

theorem right_unique :
    ¬ Endorelation.RightUnique (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => one_ne_zero (h 1 1 0 (divides_refl 1) (divides_zero 1))

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => not_zero_divides_one (h 0 0 1 (divides_refl 0) (divides_zero 1))

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => not_zero_divides_one (h 1 0 1 (divides_zero 1) (divides_refl 1))

theorem downward_directed :
    Endorelation.DownwardDirected (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun a b => ⟨1, one_divides a, one_divides b⟩

theorem upward_directed :
    Endorelation.UpwardDirected (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun a b => ⟨0, divides_zero a, divides_zero b⟩

theorem difunctional :
    ¬ Endorelation.Difunctional (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h =>
  not_zero_divides_one (h 0 0 1 1 (divides_refl 0) (divides_zero 1) (divides_refl 1))

theorem dense :
    Endorelation.Dense (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun a _ h => ⟨a, divides_refl a, h⟩

theorem complete :
    ¬ Endorelation.Complete (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h y z y_ne_z).elim y_not_z z_not_y

theorem comparable :
    ¬ Endorelation.Comparable (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h y z).elim y_not_z z_not_y

theorem incomparable :
    ¬ Endorelation.Incomparable (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h 0 0 (.inl (divides_refl 0))

theorem trichotomous :
    ¬ Endorelation.Trichotomous (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => by
  have := divides_refl 0; rcases h 0 0 with k | k | k <;> tauto

theorem ferrers :
    ¬ Endorelation.Ferrers (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h y y z z (divides_refl y) (divides_refl z)).elim y_not_z z_not_y

theorem semitransitive :
    ¬ Endorelation.Semitransitive (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h y y y z (divides_refl y) (divides_refl y)).elim y_not_z z_not_y

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h w).elim fun _ ⟨_, l, k⟩ => w_not_w l.ne k

theorem has_least :
    Endorelation.HasLeast (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  ⟨1, one_divides⟩

theorem has_greatest :
    Endorelation.HasGreatest (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  ⟨0, divides_zero⟩

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => by
  obtain ⟨m, rfl | rfl, l⟩ := h (fun x => x = y ∨ x = z) ⟨y, .inl rfl⟩
  exacts [y_not_z (l z (.inr rfl)), z_not_y (l y (.inl rfl))]

theorem set_like :
    Endorelation.SetLike (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Endorelation.setLike _

private instance : Infinite Odbas.Sedenion := .of_injective (fun r : ℝ => r • 1) fun _ _ h => Hypercomplex.real_injective h

theorem locally_finite :
    ¬ Endorelation.LocallyFinite (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Between.infinite 1 0 (id : Odbas.Sedenion → Odbas.Sedenion) (fun _ _ h => h) fun n =>
    ⟨⟨n, (one_mul n).symm⟩, ⟨0, (mul_zero n).symm⟩⟩

theorem dedekind_complete :
    Endorelation.DedekindComplete (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun Z _ ⟨u, hu⟩ => by
    by_cases h : Z 0
    · -- 0 only divides 0
      have z (v) (hv : ∀ z, Z z → Divides z v) : v = 0 := zero_divides.mp (hv 0 h)
      exact ⟨0, z u hu ▸ hu, fun v hv => z v hv ▸ divides_refl 0⟩
    · -- each other number divides 1, which divides all
      exact ⟨1, fun z hz => divides_one fun e => h (e ▸ hz), fun v _ => one_divides v⟩

theorem rigid :
    ¬ Endorelation.Rigid (fun a b => ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  (RelationMoves.times_neg (A := Sedenion) (a := 1) fun h => one_ne_zero (α := Sedenion) (by
    have e : (2 : ℝ) • (1 : Sedenion) = 0 := by rw [two_smul]; nth_rw 1 [← h]; exact neg_add_cancel _
    exact (smul_eq_zero.mp e).resolve_left two_ne_zero)).not_rigid

end endorelation.sedenion.dvd
