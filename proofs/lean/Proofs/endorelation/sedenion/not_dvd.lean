import Mathlib.Tactic.Tauto
import Odbas.Between
import Odbas.NearMisses
import Odbas.RelationMoves
import Odbas.Sizes
import Odbas.ZeroDivisors

/-! (𝕊, ∤) -/

namespace endorelation.sedenion.not_dvd
open Odbas Odbas.Sedenion

theorem universal :
    ¬ Endorelation.Universal (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h 0 0 (divides_refl 0)

theorem empty :
    ¬ Endorelation.Empty (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h 0 1 not_zero_divides_one

theorem identity :
    ¬ Endorelation.Identity (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h 0 0).mpr rfl (divides_refl 0)

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h 1 0).mpr one_ne_zero (divides_zero 1)

theorem reflexive :
    ¬ Endorelation.Reflexive (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h 0 (divides_refl 0)

theorem anti_reflexive :
    Endorelation.AntiReflexive (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun a h => h (divides_refl a)

theorem coreflexive :
    ¬ Endorelation.Coreflexive (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => zero_ne_one (h 0 1 not_zero_divides_one)

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun a _ h e => h (e ▸ divides_refl a)

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h 0 1 not_zero_divides_one (divides_refl 0)

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h 0 1 not_zero_divides_one (divides_refl 1)

theorem symmetric :
    ¬ Endorelation.Symmetric (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h 0 1 not_zero_divides_one (divides_zero 1)

theorem asymmetric :
    ¬ Endorelation.Asymmetric (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h y z y_not_z z_not_y

theorem anti_symmetric :
    ¬ Endorelation.AntiSymmetric (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => y_ne_z (h y z y_not_z z_not_y)

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun a _ h _ e => h (e ▸ divides_refl a)

theorem transitive :
    ¬ Endorelation.Transitive (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h y z y y_not_z z_not_y (divides_refl y)

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h 0 y z (fun k => y_ne (zero_divides.mp k)) y_not_z fun k =>
  z_ne (zero_divides.mp k)

theorem cotransitive :
    ¬ Endorelation.Cotransitive (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h y 1 z y_not_z).elim (· (divides_one y_ne)) (· (one_divides z))

theorem quasi_transitive :
    ¬ Endorelation.QuasiTransitive (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h v y u v_not_y y_not_u (not_not.mpr y_v) (not_not.mpr u_y)).1 v_u

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h y 1 z ⟨not_not.mpr (divides_one y_ne), not_not.mpr (one_divides y)⟩
  ⟨not_not.mpr (one_divides z), not_not.mpr (divides_one z_ne)⟩).1 y_not_z

theorem well_founded :
    ¬ Endorelation.WellFounded (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => by
  obtain ⟨m, rfl | rfl, l⟩ := h (fun x => x = y ∨ x = z) ⟨y, .inl rfl⟩
  exacts [l z (.inr rfl) z_not_y, l y (.inl rfl) y_not_z]

theorem left_total :
    ¬ Endorelation.LeftTotal (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h 1).elim fun x k => k (one_divides x)

theorem right_total :
    ¬ Endorelation.RightTotal (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h 0).elim fun x k => k (divides_zero x)

theorem right_total_except :
    Endorelation.Except.RightTotal (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) 0 :=
  fun _ h => ⟨0, fun k => h (zero_divides.mp k)⟩

theorem left_unique :
    ¬ Endorelation.LeftUnique (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => y_ne (h y z 0 y_not_z fun k => z_ne (zero_divides.mp k))

theorem right_unique :
    ¬ Endorelation.RightUnique (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => y_ne_one (h 0 y 1 (fun k => y_ne (zero_divides.mp k)) not_zero_divides_one)

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h 1 0 0 not_zero_divides_one not_zero_divides_one (divides_refl 0)

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h 0 1 1 not_zero_divides_one not_zero_divides_one (divides_refl 1)

theorem downward_directed :
    ¬ Endorelation.DownwardDirected (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h 0 0).elim fun x k => k.1 (divides_zero x)

theorem downward_directed_except :
    Endorelation.Except.DownwardDirected (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) 0 :=
  fun _ _ h i =>
  ⟨0, fun k => h (zero_divides.mp k), fun k => i (zero_divides.mp k)⟩

theorem upward_directed :
    ¬ Endorelation.UpwardDirected (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h 1 1).elim fun x k => k.1 (one_divides x)

theorem difunctional :
    ¬ Endorelation.Difunctional (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h y z 0 y y_not_z (fun k => z_ne (zero_divides.mp k))
  (fun k => y_ne (zero_divides.mp k)) (divides_refl y)

theorem dense :
    ¬ Endorelation.Dense (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h 0 1 not_zero_divides_one).elim fun x k =>
  k.2 (divides_one fun e => k.1 (e ▸ divides_refl 0))

theorem complete :
    ¬ Endorelation.Complete (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h y 1 y_ne_one).elim (· (divides_one y_ne)) (· (one_divides y))

theorem comparable :
    ¬ Endorelation.Comparable (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h 0 0).elim (· (divides_refl 0)) (· (divides_refl 0))

theorem incomparable :
    ¬ Endorelation.Incomparable (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h 0 1 (.inl not_zero_divides_one)

theorem trichotomous :
    ¬ Endorelation.Trichotomous (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => by
  have := divides_one y_ne; have := one_divides y; have := y_ne_one
  rcases h y 1 with k | k | k <;> tauto

theorem ferrers :
    ¬ Endorelation.Ferrers (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h y z z y y_not_z z_not_y).elim (· (divides_refl y)) (· (divides_refl z))

theorem semitransitive :
    ¬ Endorelation.Semitransitive (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h y z y 1 y_not_z z_not_y).elim (· (divides_one y_ne)) (· (one_divides y))

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => by
  obtain ⟨_, _, _, k⟩ := h fun _ => 0; exact k (divides_refl 0)

theorem has_least :
    ¬ Endorelation.HasLeast (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h.elim fun m k => k m (divides_refl m)

theorem has_least_except :
    Endorelation.Except.HasLeast (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) 0 :=
  ⟨0, fun _ h k => h (zero_divides.mp k)⟩

theorem has_greatest :
    ¬ Endorelation.HasGreatest (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h.elim fun m k => k m (divides_refl m)

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => (h (· = 0) ⟨0, rfl⟩).elim fun m k => k.2 m k.1 (divides_refl m)

theorem set_like :
    Endorelation.SetLike (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Between.infinite y y (fun n : ℕ => ((n + 1 : ℕ) : ℝ) • z) (fun m n h => by
      have := (smul_left_injective ℝ z_ne h); simpa using this) fun n =>
    ⟨fun ⟨c, h⟩ => y_not_z ⟨((n + 1 : ℕ) : ℝ)⁻¹ • c, by
      rw [Hypercomplex.scale_right, ← h, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]⟩,
    fun ⟨c, h⟩ => z_not_y ⟨((n + 1 : ℕ) : ℝ) • c, by rw [Hypercomplex.scale_right, ← Hypercomplex.scale_left, h]⟩⟩

theorem rigid :
    ¬ Endorelation.Rigid (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  (RelationMoves.times_neg (A := Sedenion) (a := 1) fun h => one_ne_zero (α := Sedenion) (by
    have e : (2 : ℝ) • (1 : Sedenion) = 0 := by rw [two_smul]; nth_rw 1 [← h]; exact neg_add_cancel _
    exact (smul_eq_zero.mp e).resolve_left two_ne_zero)).compl.not_rigid

theorem confluent :
    ¬ Endorelation.Confluent (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  RelationMoves.stuck (a := 0) (b := 1) (c := -1) (fun ⟨c, h⟩ => one_ne_zero (h.trans (zero_mul c)))
    (fun ⟨c, h⟩ => neg_ne_zero.mpr one_ne_zero (h.trans (zero_mul c))) (fun h => one_ne_zero (α := Sedenion) (by
    have e : (2 : ℝ) • (1 : Sedenion) = 0 := by rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
    exact (smul_eq_zero.mp e).resolve_left two_ne_zero)) (fun x h => h ⟨x, (one_mul x).symm⟩) (fun x h => h ⟨-x, by simp⟩)

theorem circular :
    ¬ Endorelation.Circular (fun a b => ¬ ∃ c, b = a * c : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  fun h => h y z y y_not_z z_not_y (divides_refl y)

end endorelation.sedenion.not_dvd
