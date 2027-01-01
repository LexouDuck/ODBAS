import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Tactic.Tauto
import Odbas.NearMisses

/-! "Divides" and "does not divide" where every element but 0 has an inverse: fields, the quaternions and the
octonions. There, an element that is not 0 divides everything, and 0 only divides itself. -/

namespace Odbas.Divisibility
open Endorelation
variable {S : Type*}

/-- `R a b` says that `a` divides `b`; `o` stands for 0. -/
structure Divides (R : S → S → Prop) (o : S) : Prop where
  iff (a b : S) : R a b ↔ a ≠ o ∨ b = o
  other : ∃ u, u ≠ o
/-- `R a b` says that `a` does not divide `b`. -/
structure Fails (R : S → S → Prop) (o : S) : Prop where
  iff (a b : S) : R a b ↔ a = o ∧ b ≠ o
  other : ∃ u, u ≠ o

theorem divides {G : Type*} [GroupWithZero G] : Divides (· ∣ · : G → G → Prop) 0 where
  iff a b := by
    constructor
    · rintro ⟨c, rfl⟩
      by_cases h : a = 0
      exacts [.inr (by rw [h, zero_mul]), .inl h]
    · rintro (h | rfl)
      exacts [⟨a⁻¹ * b, (mul_inv_cancel_left₀ h b).symm⟩, dvd_zero a]
  other := ⟨1, one_ne_zero⟩
theorem Divides.not {R : S → S → Prop} {o : S} (d : Divides R o) : Fails (fun a b => ¬ R a b) o where
  iff a b := by rw [d.iff]; tauto
  other := d.other

namespace Divides
variable {R : S → S → Prop} {o : S} (d : Divides R o)
include d
theorem of {a : S} (h : a ≠ o) (b : S) : R a b := (d.iff a b).mpr (.inl h)
theorem zero (a : S) : R a o := (d.iff a o).mpr (.inr rfl)
theorem nothing {b : S} (h : b ≠ o) : ¬ R o b := fun k => ((d.iff o b).mp k).elim (· rfl) h

theorem not_universal : ¬ Universal R := fun h => d.other.elim fun _ k => d.nothing k (h _ _)
theorem universal_except : Except.Universal R o := fun _ b h _ => d.of h b
theorem not_empty : ¬ Empty R := fun h => h o o (d.zero o)
theorem not_identity : ¬ Identity R := fun h => d.other.elim fun _ k => k ((h _ _).mp (d.zero _))
theorem not_anti_identity : ¬ AntiIdentity R := fun h => (h o o).mp (d.zero o) rfl
theorem reflexive : Endorelation.Reflexive R := fun a => (d.iff a a).mpr (em (a = o)).symm
theorem not_anti_reflexive : ¬ AntiReflexive R := fun h => h o (d.zero o)
theorem not_coreflexive : ¬ Coreflexive R := fun h => d.other.elim fun _ k => k (h _ _ (d.zero _))
theorem not_anti_coreflexive : ¬ AntiCoreflexive R := fun h => h o o (d.zero o) rfl
theorem left_quasi_reflexive : LeftQuasiReflexive R := fun a _ _ => d.reflexive a
theorem right_quasi_reflexive : RightQuasiReflexive R := fun _ b _ => d.reflexive b
theorem not_symmetric : ¬ Endorelation.Symmetric R := fun h => d.other.elim fun _ k => d.nothing k (h _ _ (d.zero _))
theorem symmetric_except : Except.Symmetric R o := fun a _ _ k _ => d.of k a
theorem not_asymmetric : ¬ Endorelation.Asymmetric R := fun h => h o o (d.zero o) (d.zero o)
/-- Two elements that are not 0 divide each other. -/
theorem not_anti_symmetric (two : ∃ u v, u ≠ o ∧ v ≠ o ∧ u ≠ v) : ¬ AntiSymmetric R := fun h => by
  obtain ⟨u, v, k, l, n⟩ := two; exact n (h u v (d.of k v) (d.of l u))
theorem not_anti_asymmetric : ¬ AntiAsymmetric R := fun h => h o o (d.zero o) (d.zero o) rfl
theorem transitive : Endorelation.Transitive R := fun a b c => by simp only [d.iff]; tauto
theorem not_anti_transitive : ¬ AntiTransitive R := fun h => h o o o (d.zero o) (d.zero o) (d.zero o)
theorem cotransitive : Cotransitive R := fun a b c => by simp only [d.iff]; tauto
theorem quasi_transitive : QuasiTransitive R := fun a b c => by simp only [d.iff]; tauto
theorem transitivity_of_incomparability : TransitivityOfIncomparability R := fun a b c => by simp only [d.iff]; tauto
theorem not_well_founded : ¬ Endorelation.WellFounded R := fun h =>
  (h (fun _ => True) ⟨o, trivial⟩).elim fun m k => k.2 m trivial (d.reflexive m)
theorem left_total : LeftTotal R := fun a => ⟨a, d.reflexive a⟩
theorem right_total : RightTotal R := fun a => ⟨a, d.reflexive a⟩
theorem not_left_unique : ¬ LeftUnique R := fun h => d.other.elim fun _ k => k (h _ o _ (d.zero _) (d.zero _))
theorem not_right_unique : ¬ RightUnique R := fun h => d.other.elim fun u k => k (h u _ _ (d.of k u) (d.zero u))
theorem not_left_euclidean : ¬ LeftEuclidean R := fun h => d.other.elim fun u k =>
  d.nothing k (h o o u (d.zero o) (d.zero u))
theorem left_euclidean_except : Except.LeftEuclidean R o := fun _ _ c _ k _ _ _ => d.of k c
theorem not_right_euclidean : ¬ RightEuclidean R := fun h => d.other.elim fun u k =>
  d.nothing k (h u o u (d.zero u) (d.of k u))
theorem right_euclidean_except : Except.RightEuclidean R o := fun _ _ c _ k _ _ _ => d.of k c
theorem downward_directed : DownwardDirected R := fun a b => d.other.imp fun _ k => ⟨d.of k a, d.of k b⟩
theorem upward_directed : UpwardDirected R := fun a b => ⟨o, d.zero a, d.zero b⟩
theorem not_difunctional : ¬ Difunctional R := fun h => d.other.elim fun u k =>
  d.nothing k (h o o u u (d.zero o) (d.zero u) (d.of k u))
theorem difunctional_except : Except.Difunctional R o := by intro a b c e h; intros; exact d.of h _
theorem dense : Endorelation.Dense R := fun a _ h => ⟨a, d.reflexive a, h⟩
theorem comparable : Comparable R := fun a b => by simp only [d.iff]; tauto
theorem not_incomparable : ¬ Incomparable R := fun h => h o o (.inl (d.zero o))
theorem not_trichotomous : ¬ Trichotomous R := fun h => by have := d.zero o; rcases h o o with k | k | k <;> tauto
theorem ferrers : Ferrers R := fun a b c e => by simp only [d.iff]; tauto
theorem semitransitive : Semitransitive R := fun a b c e => by simp only [d.iff]; tauto
theorem has_increasing_pair : HasIncreasingPair R := fun x => by
  by_cases h : x 0 = o
  · by_cases k : x 1 = o
    exacts [⟨0, 1, by decide, k ▸ d.zero _⟩, ⟨1, 2, by decide, d.of k _⟩]
  · exact ⟨0, 1, by decide, d.of h _⟩
theorem has_least : HasLeast R := d.other.imp fun _ k => d.of k
theorem has_greatest : HasGreatest R := ⟨o, d.zero⟩
theorem subsets_have_least : SubsetsHaveLeast R := fun Z ⟨x, h⟩ => by
  by_cases k : ∃ m, Z m ∧ m ≠ o
  · obtain ⟨m, l, n⟩ := k; exact ⟨m, l, fun b _ => d.of n b⟩
  · refine ⟨x, h, fun n l => ?_⟩
    rw [show n = o from not_not.mp fun e => k ⟨n, l, e⟩]; exact d.zero x
end Divides

namespace Fails
variable {R : S → S → Prop} {o : S} (d : Fails R o)
include d
theorem of {b : S} (h : b ≠ o) : R o b := (d.iff o b).mpr ⟨rfl, h⟩
theorem zero (a : S) : ¬ R a o := fun h => ((d.iff a o).mp h).2 rfl
theorem nothing {a : S} (h : a ≠ o) (b : S) : ¬ R a b := fun k => h ((d.iff a b).mp k).1

theorem not_universal : ¬ Universal R := fun h => d.zero o (h o o)
theorem not_empty : ¬ Empty R := fun h => d.other.elim fun _ k => h _ _ (d.of k)
theorem empty_except : Except.Empty R o := fun _ b h _ => d.nothing h b
theorem not_identity : ¬ Identity R := fun h => d.zero o ((h o o).mpr rfl)
theorem not_anti_identity : ¬ AntiIdentity R := fun h => d.other.elim fun u k => d.zero u ((h u o).mpr k)
theorem not_reflexive : ¬ Endorelation.Reflexive R := fun h => d.zero o (h o)
theorem anti_reflexive : AntiReflexive R := fun a => by rw [d.iff]; tauto
theorem not_coreflexive : ¬ Coreflexive R := fun h => d.other.elim fun _ k => k (h _ _ (d.of k)).symm
theorem coreflexive_except : Except.Coreflexive R o := fun _ b h _ k => absurd k (d.nothing h b)
theorem anti_coreflexive : AntiCoreflexive R := fun a b => by rw [d.iff]; rintro ⟨rfl, h⟩; exact h.symm
theorem not_left_quasi_reflexive : ¬ LeftQuasiReflexive R := fun h => d.other.elim fun _ k => d.zero o (h _ _ (d.of k))
theorem left_quasi_reflexive_except : Except.LeftQuasiReflexive R o := fun _ b h _ k => absurd k (d.nothing h b)
theorem not_right_quasi_reflexive : ¬ RightQuasiReflexive R := fun h => d.other.elim fun _ k =>
  d.nothing k _ (h _ _ (d.of k))
theorem right_quasi_reflexive_except : Except.RightQuasiReflexive R o := fun _ b h _ k => absurd k (d.nothing h b)
theorem not_symmetric : ¬ Endorelation.Symmetric R := fun h => d.other.elim fun u k => d.zero u (h _ _ (d.of k))
theorem symmetric_except : Except.Symmetric R o := fun _ b h _ k => absurd k (d.nothing h b)
theorem asymmetric : Endorelation.Asymmetric R := fun a b => by simp only [d.iff]; tauto
theorem anti_symmetric : AntiSymmetric R := fun a b h k => absurd k (d.asymmetric a b h)
theorem anti_asymmetric : AntiAsymmetric R := fun a b h _ => d.anti_coreflexive a b h
theorem transitive : Endorelation.Transitive R := fun a b c => by simp only [d.iff]; tauto
theorem anti_transitive : AntiTransitive R := fun a b c => by simp only [d.iff]; tauto
theorem cotransitive : Cotransitive R := fun a b c => by simp only [d.iff]; tauto
theorem quasi_transitive : QuasiTransitive R := fun a b c => by simp only [d.iff]; tauto
theorem transitivity_of_incomparability : TransitivityOfIncomparability R := fun a b c => by simp only [d.iff]; tauto
theorem well_founded : Endorelation.WellFounded R := fun Z ⟨x, h⟩ => by
  by_cases k : Z o
  · exact ⟨o, k, fun n _ => d.zero n⟩
  · exact ⟨x, h, fun n l => d.nothing (fun e => k (e ▸ l)) x⟩
theorem not_left_total : ¬ LeftTotal R := fun h => d.other.elim fun u k => (h u).elim (d.nothing k)
theorem not_right_total : ¬ RightTotal R := fun h => (h o).elim d.zero
theorem right_total_except : Except.RightTotal R o := fun _ h => ⟨o, d.of h⟩
theorem left_unique : LeftUnique R := fun a b c => by simp only [d.iff]; rintro ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
theorem not_right_unique (two : ∃ u v, u ≠ o ∧ v ≠ o ∧ u ≠ v) : ¬ RightUnique R := fun h => by
  obtain ⟨u, v, k, l, n⟩ := two; exact n (h o u v (d.of k) (d.of l))
theorem not_left_euclidean : ¬ LeftEuclidean R := fun h => d.other.elim fun u k => d.zero o (h u o o (d.of k) (d.of k))
theorem left_euclidean_except : Except.LeftEuclidean R o := fun a _ _ _ h _ k => absurd k (d.nothing h a)
theorem not_right_euclidean : ¬ RightEuclidean R := fun h => d.other.elim fun u k =>
  d.nothing k u (h o u u (d.of k) (d.of k))
theorem right_euclidean_except : Except.RightEuclidean R o := fun _ b _ h _ _ k => absurd k (d.nothing h b)
theorem not_downward_directed : ¬ DownwardDirected R := fun h => (h o o).elim fun x k => d.zero x k.1
theorem downward_directed_except : Except.DownwardDirected R o := fun _ _ h k => ⟨o, d.of h, d.of k⟩
theorem not_upward_directed : ¬ UpwardDirected R := fun h => d.other.elim fun u k =>
  (h u u).elim fun x l => d.nothing k x l.1
theorem difunctional : Difunctional R := fun a b c e => by simp only [d.iff]; tauto
theorem not_dense : ¬ Endorelation.Dense R := fun h => d.other.elim fun u k =>
  (h o u (d.of k)).elim fun x l => d.zero o (((d.iff x u).mp l.2).1 ▸ l.1)
theorem dense_except : Except.Dense R o := fun _ b h _ k => absurd k (d.nothing h b)
theorem not_complete (two : ∃ u v, u ≠ o ∧ v ≠ o ∧ u ≠ v) : ¬ Complete R := fun h => by
  obtain ⟨u, v, k, l, n⟩ := two; exact (h u v n).elim (d.nothing k v) (d.nothing l u)
theorem not_comparable : ¬ Comparable R := fun h => (h o o).elim (d.zero o) (d.zero o)
theorem not_incomparable : ¬ Incomparable R := fun h => d.other.elim fun u k => h o u (.inl (d.of k))
theorem incomparable_except : Except.Incomparable R o := fun a b h k l => l.elim (d.nothing h b) (d.nothing k a)
theorem not_trichotomous (two : ∃ u v, u ≠ o ∧ v ≠ o ∧ u ≠ v) : ¬ Trichotomous R := fun h => by
  obtain ⟨u, v, k, l, n⟩ := two
  have := d.nothing k v; have := d.nothing l u; rcases h u v with i | i | i <;> tauto
theorem ferrers : Ferrers R := fun a b c e => by simp only [d.iff]; tauto
theorem semitransitive : Semitransitive R := fun a b c e => by simp only [d.iff]; tauto
theorem not_has_increasing_pair : ¬ HasIncreasingPair R := fun h => by
  obtain ⟨i, j, _, k⟩ := h fun _ => o; exact d.zero o k
theorem not_has_least : ¬ HasLeast R := fun ⟨m, h⟩ => d.zero m (h o)
theorem has_least_except : Except.HasLeast R o := ⟨o, fun _ h => d.of h⟩
theorem not_has_greatest : ¬ HasGreatest R := fun ⟨m, h⟩ => d.other.elim fun _ k => d.nothing k m (h _)
theorem not_subsets_have_least : ¬ SubsetsHaveLeast R := fun h =>
  (h (· = o) ⟨o, rfl⟩).elim fun m k => d.zero m (k.2 o rfl)
end Fails

end Odbas.Divisibility
