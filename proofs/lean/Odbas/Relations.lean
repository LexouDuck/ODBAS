import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Module.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto
import Odbas.Endorelation

/-! The relations = and ≠ on any infinite set, and the relations <, >, ≤ and ≥ on any set where there is
always something above, below and in between. -/

set_option linter.unusedSectionVars false

namespace Odbas.Relations
open Endorelation
variable {S : Type*}

/-! ### = and ≠

What holds depends on how many elements there are: one, two, more, or endlessly many. -/

/-- There are at least three elements. -/
class Three (S : Type*) : Prop where
  out : ∃ a b c : S, a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem two (S : Type*) [Nontrivial S] : ∃ a b : S, a ≠ b := exists_pair_ne S
theorem three (S : Type*) [Three S] : ∃ a b c : S, a ≠ b ∧ a ≠ c ∧ b ≠ c := Three.out
instance (S : Type*) [Three S] : Nontrivial S := (three S).elim fun a ⟨b, _, h, _⟩ => ⟨a, b, h⟩
theorem other [Three S] (a b : S) : ∃ x, a ≠ x ∧ b ≠ x := by
  obtain ⟨x, y, z, h, k, l⟩ := three S
  by_contra n
  simp only [not_exists, not_and_or, not_not] at n
  have := n x; have := n y; have := n z; grind
instance (S : Type*) [Infinite S] : Three S where
  out := ⟨_, _, _, (Infinite.natEmbedding S).injective.ne (show 0 ≠ 1 by decide),
    (Infinite.natEmbedding S).injective.ne (show 0 ≠ 2 by decide), (Infinite.natEmbedding S).injective.ne (show 1 ≠ 2 by decide)⟩

namespace Eq
theorem identity : Identity (· = · : S → S → Prop) := fun _ _ => Iff.rfl
theorem reflexive : Endorelation.Reflexive (· = · : S → S → Prop) := fun _ => rfl
theorem coreflexive : Coreflexive (· = · : S → S → Prop) := fun _ _ h => h
theorem left_quasi_reflexive : LeftQuasiReflexive (· = · : S → S → Prop) := fun _ _ _ => rfl
theorem right_quasi_reflexive : RightQuasiReflexive (· = · : S → S → Prop) := fun _ _ _ => rfl
theorem symmetric : Endorelation.Symmetric (· = · : S → S → Prop) := fun _ _ h => h.symm
theorem anti_symmetric : AntiSymmetric (· = · : S → S → Prop) := fun _ _ h _ => h
theorem transitive : Endorelation.Transitive (· = · : S → S → Prop) := fun _ _ _ h k => h.trans k
theorem quasi_transitive : QuasiTransitive (· = · : S → S → Prop) := fun _ _ _ h _ n _ => absurd h.symm n
theorem left_total : LeftTotal (· = · : S → S → Prop) := fun a => ⟨a, rfl⟩
theorem right_total : RightTotal (· = · : S → S → Prop) := fun a => ⟨a, rfl⟩
theorem left_unique : LeftUnique (· = · : S → S → Prop) := fun _ _ _ h k => h.trans k.symm
theorem right_unique : RightUnique (· = · : S → S → Prop) := fun _ _ _ h k => h.symm.trans k
theorem left_euclidean : LeftEuclidean (· = · : S → S → Prop) := fun _ _ _ h k => h.trans k.symm
theorem right_euclidean : RightEuclidean (· = · : S → S → Prop) := fun _ _ _ h k => h.symm.trans k
theorem difunctional : Difunctional (· = · : S → S → Prop) := fun _ _ _ _ h k l => (h.trans k.symm).trans l
theorem dense : Endorelation.Dense (· = · : S → S → Prop) := fun a _ h => ⟨a, rfl, h⟩
/-- An endless sequence with finitely many values has the same one twice. -/
theorem has_increasing_pair [Finite S] : HasIncreasingPair (· = · : S → S → Prop) := fun x => by
  obtain ⟨i, j, n, e⟩ := Finite.exists_ne_map_eq_of_infinite x
  rcases Nat.lt_or_gt_of_ne n with l | l
  exacts [⟨i, j, l, e⟩, ⟨j, i, l, e.symm⟩]
theorem not_has_increasing_pair [Infinite S] : ¬ HasIncreasingPair (· = · : S → S → Prop) := fun h => by
  obtain ⟨i, j, l, e⟩ := h (Infinite.natEmbedding S)
  exact l.ne ((Infinite.natEmbedding S).injective e)

section
variable [Nonempty S]
theorem not_empty : ¬ Empty (· = · : S → S → Prop) := fun h => ‹Nonempty S›.elim fun a => h a a rfl
theorem not_anti_identity : ¬ AntiIdentity (· = · : S → S → Prop) := fun h => ‹Nonempty S›.elim fun a => (h a a).mp rfl rfl
theorem not_anti_reflexive : ¬ AntiReflexive (· = · : S → S → Prop) := fun h => ‹Nonempty S›.elim fun a => h a rfl
theorem not_anti_coreflexive : ¬ AntiCoreflexive (· = · : S → S → Prop) := fun h => ‹Nonempty S›.elim fun a => h a a rfl rfl
theorem not_asymmetric : ¬ Endorelation.Asymmetric (· = · : S → S → Prop) := fun h => ‹Nonempty S›.elim fun a => h a a rfl rfl
theorem not_anti_asymmetric : ¬ AntiAsymmetric (· = · : S → S → Prop) := fun h => ‹Nonempty S›.elim fun a => h a a rfl rfl rfl
theorem not_anti_transitive : ¬ AntiTransitive (· = · : S → S → Prop) := fun h => ‹Nonempty S›.elim fun a => h a a a rfl rfl rfl
theorem not_well_founded : ¬ Endorelation.WellFounded (· = · : S → S → Prop) := fun h => ‹Nonempty S›.elim fun a =>
  (h (fun _ => True) ⟨a, trivial⟩).elim fun m k => k.2 m trivial rfl
theorem not_incomparable : ¬ Incomparable (· = · : S → S → Prop) := fun h => ‹Nonempty S›.elim fun a => h a a (.inl rfl)
theorem not_trichotomous : ¬ Trichotomous (· = · : S → S → Prop) := fun h => ‹Nonempty S›.elim fun a => by
  rcases h a a with k | k | k <;> tauto
end
section
variable [Nontrivial S]
theorem not_universal : ¬ Universal (· = · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ => n (h a b)
theorem not_cotransitive : ¬ Cotransitive (· = · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ =>
  (h a b a rfl).elim n (Ne.symm n)
theorem not_transitivity_of_incomparability : ¬ TransitivityOfIncomparability (· = · : S → S → Prop) :=
  fun h => (two S).elim fun a ⟨b, n⟩ => (h a b a ⟨n, n.symm⟩ ⟨n.symm, n⟩).1 rfl
theorem not_downward_directed : ¬ DownwardDirected (· = · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ =>
  (h a b).elim fun _ k => n (k.1.symm.trans k.2)
theorem not_upward_directed : ¬ UpwardDirected (· = · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ =>
  (h a b).elim fun _ k => n (k.1.trans k.2.symm)
theorem not_complete : ¬ Complete (· = · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ =>
  (h a b n).elim n (Ne.symm n)
theorem not_comparable : ¬ Comparable (· = · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ =>
  (h a b).elim n (Ne.symm n)
theorem not_ferrers : ¬ Ferrers (· = · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ =>
  (h a a b b rfl rfl).elim n (Ne.symm n)
theorem not_semitransitive : ¬ Semitransitive (· = · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ =>
  (h a a a b rfl rfl).elim n (Ne.symm n)
theorem not_has_least : ¬ HasLeast (· = · : S → S → Prop) := fun ⟨_, h⟩ => (two S).elim fun a ⟨b, n⟩ =>
  n ((h a).symm.trans (h b))
theorem not_has_greatest : ¬ HasGreatest (· = · : S → S → Prop) := fun ⟨_, h⟩ => (two S).elim fun a ⟨b, n⟩ =>
  n ((h a).trans (h b).symm)
theorem not_subsets_have_least : ¬ SubsetsHaveLeast (· = · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ =>
  (h (fun _ => True) ⟨a, trivial⟩).elim fun _ k => n ((k.2 a trivial).symm.trans (k.2 b trivial))
end
end Eq

namespace Ne
theorem anti_identity : AntiIdentity (· ≠ · : S → S → Prop) := fun _ _ => Iff.rfl
theorem anti_reflexive : AntiReflexive (· ≠ · : S → S → Prop) := fun _ h => h rfl
theorem anti_coreflexive : AntiCoreflexive (· ≠ · : S → S → Prop) := fun _ _ h => h
theorem symmetric : Endorelation.Symmetric (· ≠ · : S → S → Prop) := fun _ _ h => h.symm
theorem anti_asymmetric : AntiAsymmetric (· ≠ · : S → S → Prop) := fun _ _ h _ => h
theorem cotransitive : Cotransitive (· ≠ · : S → S → Prop) := fun a b c h => by
  by_cases k : a = b
  · exact .inr (k ▸ h)
  · exact .inl k
theorem quasi_transitive : QuasiTransitive (· ≠ · : S → S → Prop) := fun _ _ _ h _ n _ => absurd h.symm n
theorem transitivity_of_incomparability : TransitivityOfIncomparability (· ≠ · : S → S → Prop) := fun a b c h k => by
  obtain rfl := not_not.mp h.1; exact k
theorem complete : Complete (· ≠ · : S → S → Prop) := fun _ _ h => .inl h

section
variable [Nonempty S]
theorem not_identity : ¬ Identity (· ≠ · : S → S → Prop) := fun h => ‹Nonempty S›.elim fun a => (h a a).mpr rfl rfl
theorem not_universal : ¬ Universal (· ≠ · : S → S → Prop) := fun h => ‹Nonempty S›.elim fun a => h a a rfl
theorem not_reflexive : ¬ Endorelation.Reflexive (· ≠ · : S → S → Prop) := fun h => ‹Nonempty S›.elim fun a => h a rfl
theorem not_comparable : ¬ Comparable (· ≠ · : S → S → Prop) := fun h => ‹Nonempty S›.elim fun a =>
  (h a a).elim (· rfl) (· rfl)
theorem not_has_increasing_pair : ¬ HasIncreasingPair (· ≠ · : S → S → Prop) := fun h => ‹Nonempty S›.elim fun a => by
  obtain ⟨_, _, _, e⟩ := h fun _ => a; exact e rfl
theorem not_has_least : ¬ HasLeast (· ≠ · : S → S → Prop) := fun ⟨m, h⟩ => h m rfl
theorem not_has_greatest : ¬ HasGreatest (· ≠ · : S → S → Prop) := fun ⟨m, h⟩ => h m rfl
theorem not_subsets_have_least : ¬ SubsetsHaveLeast (· ≠ · : S → S → Prop) := fun h => ‹Nonempty S›.elim fun a =>
  (h (fun _ => True) ⟨a, trivial⟩).elim fun m k => k.2 m trivial rfl
end
section
variable [Nontrivial S]
theorem not_empty : ¬ Empty (· ≠ · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ => h a b n
theorem not_coreflexive : ¬ Coreflexive (· ≠ · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ => n (h a b n)
theorem not_left_quasi_reflexive : ¬ LeftQuasiReflexive (· ≠ · : S → S → Prop) := fun h =>
  (two S).elim fun a ⟨b, n⟩ => h a b n rfl
theorem not_right_quasi_reflexive : ¬ RightQuasiReflexive (· ≠ · : S → S → Prop) := fun h =>
  (two S).elim fun a ⟨b, n⟩ => h a b n rfl
theorem not_asymmetric : ¬ Endorelation.Asymmetric (· ≠ · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ => h a b n n.symm
theorem not_anti_symmetric : ¬ AntiSymmetric (· ≠ · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ =>
  n (h a b n n.symm)
theorem not_transitive : ¬ Endorelation.Transitive (· ≠ · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ =>
  h a b a n n.symm rfl
theorem not_well_founded : ¬ Endorelation.WellFounded (· ≠ · : S → S → Prop) := fun h => (two S).elim fun a _ =>
  (h (fun _ => True) ⟨a, trivial⟩).elim fun m k => (exists_ne m).elim fun x l => k.2 x trivial l
theorem left_total : LeftTotal (· ≠ · : S → S → Prop) := fun a => (exists_ne a).imp fun _ => Ne.symm
theorem right_total : RightTotal (· ≠ · : S → S → Prop) := exists_ne
theorem not_left_euclidean : ¬ LeftEuclidean (· ≠ · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ =>
  h a b b n.symm n.symm rfl
theorem not_right_euclidean : ¬ RightEuclidean (· ≠ · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ =>
  h a b b n n rfl
theorem not_incomparable : ¬ Incomparable (· ≠ · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ => h a b (.inl n)
theorem not_trichotomous : ¬ Trichotomous (· ≠ · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ => by
  rcases h a b with k | k | k <;> tauto
theorem not_ferrers : ¬ Ferrers (· ≠ · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ =>
  (h a b b a n n.symm).elim (· rfl) (· rfl)
theorem not_semitransitive : ¬ Semitransitive (· ≠ · : S → S → Prop) := fun h => (two S).elim fun a ⟨b, n⟩ =>
  (h a b a a n n.symm).elim (· rfl) (· rfl)
end
section
variable [Three S]
theorem not_anti_transitive : ¬ AntiTransitive (· ≠ · : S → S → Prop) := fun h =>
  (three S).elim fun a ⟨b, c, k, l, m⟩ => h a b c k m l
theorem not_left_unique : ¬ LeftUnique (· ≠ · : S → S → Prop) := fun h =>
  (three S).elim fun a ⟨b, c, k, l, m⟩ => k (h a c b l m)
theorem not_right_unique : ¬ RightUnique (· ≠ · : S → S → Prop) := fun h =>
  (three S).elim fun a ⟨b, c, k, l, m⟩ => m (h a b c k l)
theorem not_difunctional : ¬ Difunctional (· ≠ · : S → S → Prop) := fun h =>
  (three S).elim fun a ⟨b, c, k, l, m⟩ => h a b c a k m.symm l.symm rfl
theorem downward_directed : DownwardDirected (· ≠ · : S → S → Prop) := fun a b =>
  (other a b).imp fun _ h => ⟨h.1.symm, h.2.symm⟩
theorem upward_directed : UpwardDirected (· ≠ · : S → S → Prop) := other
theorem many_to_many : ManyToMany (· ≠ · : S → S → Prop) := ⟨not_left_unique, not_right_unique⟩
theorem dense : Endorelation.Dense (· ≠ · : S → S → Prop) := fun a b _ => (other a b).imp fun _ h => ⟨h.1, h.2.symm⟩
end

/-! With a single element, no two are different; and with two, no third one is different from both. -/

theorem not_left_total_of_one [Subsingleton S] [Nonempty S] : ¬ LeftTotal (· ≠ · : S → S → Prop) := fun h =>
  ‹Nonempty S›.elim fun a => (h a).elim fun _ n => n (Subsingleton.elim _ _)
theorem not_right_total_of_one [Subsingleton S] [Nonempty S] : ¬ RightTotal (· ≠ · : S → S → Prop) := fun h =>
  ‹Nonempty S›.elim fun a => (h a).elim fun _ n => n (Subsingleton.elim _ _)
theorem not_downward_directed_of_one [Subsingleton S] [Nonempty S] : ¬ DownwardDirected (· ≠ · : S → S → Prop) := fun h =>
  ‹Nonempty S›.elim fun a => (h a a).elim fun _ n => n.1 (Subsingleton.elim _ _)
theorem not_upward_directed_of_one [Subsingleton S] [Nonempty S] : ¬ UpwardDirected (· ≠ · : S → S → Prop) := fun h =>
  ‹Nonempty S›.elim fun a => (h a a).elim fun _ n => n.1 (Subsingleton.elim _ _)
theorem not_many_to_many_of_one [Subsingleton S] : ¬ ManyToMany (· ≠ · : S → S → Prop) := fun h =>
  h.1 fun _ _ _ _ _ => Subsingleton.elim _ _
section
variable {a b : S} (n : a ≠ b) (h : ∀ x, x = a ∨ x = b)
include n h
theorem not_downward_directed_of_two : ¬ DownwardDirected (· ≠ · : S → S → Prop) := fun k => by
  obtain ⟨x, l, m⟩ := k a b; exact (h x).elim l m
theorem not_upward_directed_of_two : ¬ UpwardDirected (· ≠ · : S → S → Prop) := fun k => by
  obtain ⟨x, l, m⟩ := k a b; exact (h x).elim (Ne.symm l) (Ne.symm m)
theorem not_dense_of_two : ¬ Endorelation.Dense (· ≠ · : S → S → Prop) := fun k => by
  obtain ⟨x, l, m⟩ := k a b n; exact (h x).elim (Ne.symm l) m
omit n in
theorem not_many_to_many_of_two : ¬ ManyToMany (· ≠ · : S → S → Prop) := fun k => k.1 fun x y z l m => by
  have := h x; have := h y; have := h z; grind
end
theorem dense_unless_two (h : Subsingleton S ∨ Three S) : Endorelation.Dense (· ≠ · : S → S → Prop) := by
  rcases h with h | h
  exacts [fun a b n => absurd (h.elim a b) n, dense]
end Ne

/-! ### Orders without ends and without gaps -/

/-- What holds for < also holds for >, as these conditions are the same from the other side. -/
structure Open (R : S → S → Prop) : Prop where
  some : Nonempty S
  irrefl (a : S) : ¬ R a a
  trans {a b c : S} : R a b → R b c → R a c
  up (a : S) : ∃ b, R a b
  down (a : S) : ∃ b, R b a
  between {a b : S} : R a b → ∃ x, R a x ∧ R x b
/-- Of two elements, there is always one that comes first. -/
structure Line (R : S → S → Prop) : Prop extends Open R where
  total (a b : S) : R a b ∨ a = b ∨ R b a
/-- There are elements with nothing above both of them, nor below. -/
structure Lines (R : S → S → Prop) : Prop extends Open R where
  apart : ∃ p q, (∀ x, (R p x ∨ p = x) → ¬ (R q x ∨ q = x)) ∧ ∀ x, (R x p ∨ x = p) → ¬ (R x q ∨ x = q)

theorem Open.flip {R : S → S → Prop} (o : Open R) : Open fun a b => R b a where
  some := o.some
  irrefl := o.irrefl
  trans h k := o.trans k h
  up := o.down
  down := o.up
  between h := (o.between h).imp fun _ k => ⟨k.2, k.1⟩
theorem Line.flip {R : S → S → Prop} (o : Line R) : Line fun a b => R b a where
  toOpen := o.toOpen.flip
  total a b := by rcases o.total a b with h | h | h <;> tauto
theorem Lines.flip {R : S → S → Prop} (o : Lines R) : Lines fun a b => R b a where
  toOpen := o.toOpen.flip
  apart := by
    obtain ⟨p, q, h, k⟩ := o.apart
    exact ⟨p, q, fun x l m => k x (l.imp id Eq.symm) (m.imp id Eq.symm), fun x l m => h x (l.imp id Eq.symm) (m.imp id Eq.symm)⟩

variable {R : S → S → Prop}

namespace Open
variable (o : Open R)
include o
theorem asymm {a b : S} (h : R a b) : ¬ R b a := fun k => o.irrefl a (o.trans h k)
theorem ne {a b : S} (h : R a b) : a ≠ b := fun e => o.irrefl b (e ▸ h)
/-- Three in a row. -/
theorem row : ∃ a b c, R a b ∧ R b c := by
  obtain ⟨a⟩ := o.some
  obtain ⟨b, h⟩ := o.up a
  obtain ⟨c, k⟩ := o.up b; exact ⟨a, b, c, h, k⟩
/-- An endless way down. -/
theorem descent : ∃ x : ℕ → S, ∀ i j, i < j → R (x j) (x i) := by
  obtain ⟨a⟩ := o.some
  choose f hf using o.down
  refine ⟨fun n => f^[n] a, fun i j h => ?_⟩
  induction h with
  | refl => show R (f^[i + 1] a) _; rw [Function.iterate_succ_apply']; exact hf _
  | @step m _ ih => show R (f^[m + 1] a) _; rw [Function.iterate_succ_apply']; exact o.trans (hf _) ih

theorem not_universal : ¬ Universal R := fun h => o.some.elim fun a => o.irrefl a (h a a)
theorem not_empty : ¬ Empty R := fun h => o.row.elim fun a ⟨b, _, k, _⟩ => h a b k
theorem not_identity : ¬ Identity R := fun h => o.some.elim fun a => o.irrefl a ((h a a).mpr rfl)
theorem not_anti_identity : ¬ AntiIdentity R := fun h => o.row.elim fun a ⟨b, _, k, _⟩ =>
  o.asymm k ((h b a).mpr (o.ne k).symm)
theorem not_reflexive : ¬ Endorelation.Reflexive R := fun h => o.some.elim fun a => o.irrefl a (h a)
theorem anti_reflexive : AntiReflexive R := o.irrefl
theorem not_coreflexive : ¬ Coreflexive R := fun h => o.row.elim fun a ⟨b, _, k, _⟩ => o.ne k (h a b k)
theorem anti_coreflexive : AntiCoreflexive R := fun _ _ => o.ne
theorem not_left_quasi_reflexive : ¬ LeftQuasiReflexive R := fun h => o.row.elim fun a ⟨b, _, k, _⟩ => o.irrefl a (h a b k)
theorem not_right_quasi_reflexive : ¬ RightQuasiReflexive R := fun h => o.row.elim fun a ⟨b, _, k, _⟩ => o.irrefl b (h a b k)
theorem not_symmetric : ¬ Endorelation.Symmetric R := fun h => o.row.elim fun a ⟨b, _, k, _⟩ => o.asymm k (h a b k)
theorem asymmetric : Endorelation.Asymmetric R := fun _ _ => o.asymm
theorem anti_symmetric : AntiSymmetric R := fun _ _ h k => absurd k (o.asymm h)
theorem anti_asymmetric : AntiAsymmetric R := fun _ _ h _ => o.ne h
theorem transitive : Endorelation.Transitive R := fun _ _ _ => o.trans
theorem not_anti_transitive : ¬ AntiTransitive R := fun h => o.row.elim fun a ⟨b, c, k, l⟩ => h a b c k l (o.trans k l)
theorem quasi_transitive : QuasiTransitive R := fun _ _ _ h k _ _ => ⟨o.trans h k, o.asymm (o.trans h k)⟩
theorem not_well_founded : ¬ Endorelation.WellFounded R := fun h => o.some.elim fun a =>
  (h (fun _ => True) ⟨a, trivial⟩).elim fun m k => (o.down m).elim fun x l => k.2 x trivial l
theorem left_total : LeftTotal R := o.up
theorem right_total : RightTotal R := o.down
theorem not_left_unique : ¬ LeftUnique R := fun h => o.row.elim fun a ⟨b, c, k, l⟩ => o.ne k (h a c b (o.trans k l) l)
theorem not_right_unique : ¬ RightUnique R := fun h => o.row.elim fun a ⟨b, c, k, l⟩ => o.ne l (h a b c k (o.trans k l))
theorem not_left_euclidean : ¬ LeftEuclidean R := fun h => o.row.elim fun a ⟨b, _, k, _⟩ => o.irrefl a (h b a a k k)
theorem not_right_euclidean : ¬ RightEuclidean R := fun h => o.row.elim fun a ⟨b, _, k, _⟩ => o.irrefl b (h a b b k k)
theorem not_difunctional : ¬ Difunctional R := fun h => o.row.elim fun a ⟨b, c, k, l⟩ =>
  o.irrefl b (h b c a b l (o.trans k l) k)
theorem dense : Endorelation.Dense R := fun _ _ => o.between
theorem not_comparable : ¬ Comparable R := fun h => o.some.elim fun a => (h a a).elim (o.irrefl a) (o.irrefl a)
theorem not_incomparable : ¬ Incomparable R := fun h => o.row.elim fun a ⟨b, _, k, _⟩ => h a b (.inl k)
theorem not_has_increasing_pair : ¬ HasIncreasingPair R := fun h => o.descent.elim fun x k => by
  obtain ⟨i, j, l, e⟩ := h x; exact o.asymm e (k i j l)
theorem not_has_least : ¬ HasLeast R := fun ⟨m, h⟩ => o.irrefl m (h m)
theorem not_has_greatest : ¬ HasGreatest R := fun ⟨m, h⟩ => o.irrefl m (h m)
theorem not_subsets_have_least : ¬ SubsetsHaveLeast R := fun h => o.some.elim fun a =>
  (h (fun _ => True) ⟨a, trivial⟩).elim fun m k => o.irrefl m (k.2 m trivial)
end Open

namespace Line
variable (o : Line R)
include o
theorem cotransitive : Cotransitive R := fun a b c h => by
  rcases o.total a b with k | rfl | k
  · exact .inl k
  · exact .inr h
  · exact .inr (o.trans k h)
theorem complete : Complete R := fun a b n => by
  rcases o.total a b with k | k | k
  exacts [.inl k, absurd k n, .inr k]
theorem eq_of_not {a b : S} (h : ¬ R a b ∧ ¬ R b a) : a = b := by
  rcases o.total a b with k | k | k
  exacts [absurd k h.1, k, absurd k h.2]
theorem transitivity_of_incomparability : TransitivityOfIncomparability R := fun a b c h k => by
  obtain rfl := o.eq_of_not h; exact k
theorem trichotomous : Trichotomous R := fun a b => by
  rcases o.total a b with k | rfl | k
  · exact .inl ⟨k, o.asymm k, o.ne k⟩
  · exact .inr (.inr ⟨o.irrefl a, o.irrefl a, rfl⟩)
  · exact .inr (.inl ⟨o.asymm k, k, (o.ne k).symm⟩)
theorem ferrers : Ferrers R := fun a b c d h k => by
  rcases o.total a c with l | rfl | l
  exacts [.inl (o.trans l k), .inl k, .inr (o.trans l h)]
theorem semitransitive : Semitransitive R := fun a b c d h k => by
  rcases o.total b d with l | rfl | l
  exacts [.inl (o.trans h l), .inl h, .inr (o.trans l k)]
theorem upward_directed : UpwardDirected R := fun a b => by
  rcases o.total a b with l | rfl | l
  · obtain ⟨x, h⟩ := o.up b; exact ⟨x, o.trans l h, h⟩
  · obtain ⟨x, h⟩ := o.up a; exact ⟨x, h, h⟩
  · obtain ⟨x, h⟩ := o.up a; exact ⟨x, h, o.trans l h⟩
theorem downward_directed : DownwardDirected R := o.flip.upward_directed
end Line

namespace Lines
variable (o : Lines R)
include o
/-- Two steps up from `q`, and no way from there to `p`, nor back. -/
theorem beside : ∃ p q r s, R q r ∧ R r s ∧ ¬ R q p ∧ ¬ R r p ∧ ¬ R s p ∧ ¬ R p q ∧ ¬ R p r ∧ ¬ R p s ∧
    p ≠ q ∧ p ≠ r ∧ p ≠ s := by
  obtain ⟨p, q, h, k⟩ := o.apart
  obtain ⟨r, l⟩ := o.up q
  obtain ⟨s, m⟩ := o.up r
  have n := o.trans l m
  refine ⟨p, q, r, s, l, m, fun e => h p (.inr rfl) (.inl e), fun e => h p (.inr rfl) (.inl (o.trans l e)),
    fun e => h p (.inr rfl) (.inl (o.trans n e)), fun e => h q (.inl e) (.inr rfl), fun e => h r (.inl e) (.inl l),
    fun e => h s (.inl e) (.inl n), fun e => h p (.inr rfl) (.inr e.symm), ?_, ?_⟩
  · rintro rfl; exact h p (.inr rfl) (.inl l)
  · rintro rfl; exact h p (.inr rfl) (.inl n)
theorem not_cotransitive : ¬ Cotransitive R := fun h => by
  obtain ⟨p, q, r, s, l, _⟩ := o.beside; rcases h q p r l with k | k <;> tauto
theorem not_complete : ¬ Complete R := fun h => by
  obtain ⟨p, q, r, s, l⟩ := o.beside; rcases h p q (by tauto) with k | k <;> tauto
theorem not_transitivity_of_incomparability : ¬ TransitivityOfIncomparability R := fun h => by
  obtain ⟨p, q, r, s, l⟩ := o.beside; exact (h q p r (by tauto) (by tauto)).1 l.1
theorem not_trichotomous : ¬ Trichotomous R := fun h => by
  obtain ⟨p, q, r, s, l⟩ := o.beside; rcases h p q with k | k | k <;> tauto
theorem not_ferrers : ¬ Ferrers R := fun h => by
  obtain ⟨p, q, a, b⟩ := o.apart
  obtain ⟨x, k⟩ := o.up p
  obtain ⟨y, l⟩ := o.up q
  exact (h p x q y k l).elim (fun m => a y (.inl m) (.inl l)) fun m => a x (.inl k) (.inl m)
theorem not_semitransitive : ¬ Semitransitive R := fun h => by
  obtain ⟨p, q, r, s, l⟩ := o.beside; rcases h q r s p (by tauto) (by tauto) with k | k <;> tauto
theorem not_upward_directed : ¬ UpwardDirected R := fun h => by
  obtain ⟨p, q, k, _⟩ := o.apart
  obtain ⟨x, l, m⟩ := h p q; exact k x (.inl l) (.inl m)
theorem not_downward_directed : ¬ DownwardDirected R := o.flip.not_upward_directed
end Lines

/-! ### The same, with a ≤ a -/

section
variable {L : S → S → Prop} (le : ∀ a b, L a b ↔ R a b ∨ a = b) (o : Open R)
include le o
theorem refl (a : S) : L a a := (le a a).mpr (.inr rfl)
theorem of (a b : S) (h : R a b) : L a b := (le a b).mpr (.inl h)
theorem back (a b : S) (h : R a b) : ¬ L b a := fun k => ((le b a).mp k).elim (o.asymm h) (o.ne h).symm

namespace Open.Weak
theorem not_universal : ¬ Universal L := fun h => o.row.elim fun a ⟨b, _, k, _⟩ => back le o a b k (h b a)
theorem not_empty : ¬ Empty L := fun h => o.some.elim fun a => h a a (refl le o a)
theorem not_identity : ¬ Identity L := fun h => o.row.elim fun a ⟨b, _, k, _⟩ => o.ne k ((h a b).mp (of le o a b k))
theorem not_anti_identity : ¬ AntiIdentity L := fun h => o.some.elim fun a => (h a a).mp (refl le o a) rfl
theorem reflexive : Endorelation.Reflexive L := refl le o
theorem not_anti_reflexive : ¬ AntiReflexive L := fun h => o.some.elim fun a => h a (refl le o a)
theorem not_coreflexive : ¬ Coreflexive L := fun h => o.row.elim fun a ⟨b, _, k, _⟩ => o.ne k (h a b (of le o a b k))
theorem not_anti_coreflexive : ¬ AntiCoreflexive L := fun h => o.some.elim fun a => h a a (refl le o a) rfl
theorem left_quasi_reflexive : LeftQuasiReflexive L := fun a _ _ => refl le o a
theorem right_quasi_reflexive : RightQuasiReflexive L := fun _ b _ => refl le o b
theorem not_symmetric : ¬ Endorelation.Symmetric L := fun h => o.row.elim fun a ⟨b, _, k, _⟩ => back le o a b k (h a b (of le o a b k))
theorem not_asymmetric : ¬ Endorelation.Asymmetric L := fun h => o.some.elim fun a => h a a (refl le o a) (refl le o a)
theorem anti_symmetric : AntiSymmetric L := fun a b h k => ((le a b).mp h).elim (fun l => absurd k (back le o a b l)) id
theorem not_anti_asymmetric : ¬ AntiAsymmetric L := fun h => o.some.elim fun a => h a a (refl le o a) (refl le o a) rfl
theorem transitive : Endorelation.Transitive L := fun a b c h k => by
  rcases (le a b).mp h with h | rfl
  · rcases (le b c).mp k with k | rfl
    · exact of le o a c (o.trans h k)
    · exact of le o a b h
  · exact k
theorem not_anti_transitive : ¬ AntiTransitive L := fun h => o.some.elim fun a =>
  h a a a (refl le o a) (refl le o a) (refl le o a)
theorem quasi_transitive : QuasiTransitive L := fun a b c h k l m =>
  ⟨transitive le o a b c h k, fun n => l (transitive le o b c a k n)⟩
theorem not_well_founded : ¬ Endorelation.WellFounded L := fun h => o.some.elim fun a =>
  (h (fun _ => True) ⟨a, trivial⟩).elim fun m k => k.2 m trivial (refl le o m)
theorem left_total : LeftTotal L := fun a => ⟨a, refl le o a⟩
theorem right_total : RightTotal L := fun a => ⟨a, refl le o a⟩
theorem not_left_unique : ¬ LeftUnique L := fun h => o.row.elim fun a ⟨b, _, k, _⟩ =>
  o.ne k (h a b b (of le o a b k) (refl le o b))
theorem not_right_unique : ¬ RightUnique L := fun h => o.row.elim fun a ⟨b, _, k, _⟩ =>
  o.ne k (h a a b (refl le o a) (of le o a b k))
theorem not_left_euclidean : ¬ LeftEuclidean L := fun h => o.row.elim fun a ⟨b, _, k, _⟩ =>
  back le o a b k (h b b a (refl le o b) (of le o a b k))
theorem not_right_euclidean : ¬ RightEuclidean L := fun h => o.row.elim fun a ⟨b, _, k, _⟩ =>
  back le o a b k (h a b a (of le o a b k) (refl le o a))
theorem not_difunctional : ¬ Difunctional L := fun h => o.row.elim fun a ⟨b, _, k, _⟩ =>
  back le o a b k (h b b a a (refl le o b) (of le o a b k) (refl le o a))
theorem dense : Endorelation.Dense L := fun a _ h => ⟨a, refl le o a, h⟩
theorem not_incomparable : ¬ Incomparable L := fun h => o.some.elim fun a => h a a (.inl (refl le o a))
theorem not_trichotomous : ¬ Trichotomous L := fun h => o.some.elim fun a => by
  have := refl le o a; rcases h a a with k | k | k <;> tauto
theorem not_has_increasing_pair : ¬ HasIncreasingPair L := fun h => o.descent.elim fun x k => by
  obtain ⟨i, j, l, e⟩ := h x; exact back le o _ _ (k i j l) e
theorem not_has_least : ¬ HasLeast L := fun ⟨m, h⟩ => (o.down m).elim fun x k => back le o x m k (h x)
theorem not_has_greatest : ¬ HasGreatest L := fun ⟨m, h⟩ => (o.up m).elim fun x k => back le o m x k (h x)
theorem not_subsets_have_least : ¬ SubsetsHaveLeast L := fun h => o.some.elim fun a =>
  not_has_least le o ((h (fun _ => True) ⟨a, trivial⟩).imp fun _ k x => k.2 x trivial)
end Open.Weak
end

section
variable {L : S → S → Prop} (le : ∀ a b, L a b ↔ R a b ∨ a = b)
namespace Line.Weak
variable (o : Line R)
include le o
theorem comparable : Comparable L := fun a b => by
  rcases o.total a b with k | rfl | k
  exacts [.inl (of le o.toOpen a b k), .inl (refl le o.toOpen a), .inr (of le o.toOpen b a k)]
end Line.Weak

namespace Lines.Weak
variable (o : Lines R)
include le o
/-- As for <, there are elements beside each other. -/
theorem beside : ∃ p q r, L q r ∧ ¬ L q p ∧ ¬ L r p ∧ ¬ L p q ∧ ¬ L p r ∧ p ≠ q := by
  obtain ⟨p, q, r, _, h, _, a, b, _, c, d, _, e, f, _⟩ := o.beside
  have := e.symm; have := f.symm
  refine ⟨p, q, r, of le o.toOpen q r h, ?_, ?_, ?_, ?_, e⟩ <;> rw [le] <;> tauto
theorem not_cotransitive : ¬ Cotransitive L := fun h => by
  obtain ⟨p, q, r, l⟩ := beside le o; rcases h q p r l.1 with k | k <;> tauto
theorem not_complete : ¬ Complete L := fun h => by
  obtain ⟨p, q, r, l⟩ := beside le o; rcases h p q (by tauto) with k | k <;> tauto
theorem not_comparable : ¬ Comparable L := fun h => by
  obtain ⟨p, q, r, l⟩ := beside le o; rcases h p q with k | k <;> tauto
theorem not_transitivity_of_incomparability : ¬ TransitivityOfIncomparability L := fun h => by
  obtain ⟨p, q, r, l⟩ := beside le o; exact (h q p r (by tauto) (by tauto)).1 l.1
theorem not_ferrers : ¬ Ferrers L := fun h => by
  obtain ⟨p, q, r, l⟩ := beside le o
  rcases h p p q q (refl le o.toOpen p) (refl le o.toOpen q) with k | k <;> tauto
theorem not_semitransitive : ¬ Semitransitive L := fun h => by
  obtain ⟨p, q, r, l⟩ := beside le o
  rcases h q q q p (refl le o.toOpen q) (refl le o.toOpen q) with k | k <;> tauto
theorem not_upward_directed : ¬ UpwardDirected L := fun h => by
  obtain ⟨p, q, k, _⟩ := o.apart
  obtain ⟨x, l, m⟩ := h p q; exact k x ((le p x).mp l) ((le q x).mp m)
theorem not_downward_directed : ¬ DownwardDirected L := fun h => by
  obtain ⟨p, q, _, k⟩ := o.apart
  obtain ⟨x, l, m⟩ := h p q; exact k x ((le x p).mp l) ((le x q).mp m)
end Lines.Weak
end

/-! ### On numbers -/

theorem line (K : Type*) [LinearOrder K] [Nonempty K] [NoMinOrder K] [NoMaxOrder K] [DenselyOrdered K] :
    Line (· < · : K → K → Prop) where
  some := inferInstance
  irrefl := lt_irrefl
  trans := lt_trans
  up := exists_gt
  down := exists_lt
  between := exists_between
  total := lt_trichotomy
theorem le_iff {K : Type*} [LinearOrder K] (a b : K) : a ≤ b ↔ a < b ∨ a = b := le_iff_lt_or_eq

end Relations

/-! On ℂ, ℍ, 𝕆 and 𝕊 there is no order between all the numbers that goes with + and ×: i² would have to
be positive. But there is one that only compares the numbers that a real number leads from one to the
other. -/

namespace RealStep
variable {A : Type*} [AddCommGroup A] [Module ℝ A] [One A]

/-- a < b when b is a, plus a positive real number. -/
def lt (a b : A) : Prop := ∃ r : ℝ, 0 < r ∧ a + r • 1 = b
/-- a ≤ b when b is a, plus a real number that is not negative. -/
def le (a b : A) : Prop := ∃ r : ℝ, 0 ≤ r ∧ a + r • 1 = b

theorem le_iff (a b : A) : le a b ↔ lt a b ∨ a = b := by
  constructor
  · rintro ⟨r, h, rfl⟩
    rcases h.eq_or_lt with rfl | h
    · right; rw [zero_smul, add_zero]
    · exact .inl ⟨r, h, rfl⟩
  · rintro (⟨r, h, rfl⟩ | rfl)
    · exact ⟨r, h.le, rfl⟩
    · exact ⟨0, le_rfl, by rw [zero_smul, add_zero]⟩

/-- `i` is a number that is not real. -/
theorem lines {i : A} (one : (1 : A) ≠ 0) (h : ∀ r : ℝ, r • (1 : A) ≠ i) :
    Relations.Lines (lt : A → A → Prop) where
  some := ⟨i⟩
  irrefl a := by
    rintro ⟨r, p, e⟩
    rcases smul_eq_zero.mp (add_eq_left.mp e) with e | e
    exacts [p.ne' e, one e]
  trans := by rintro a _ _ ⟨r, p, rfl⟩ ⟨s, q, rfl⟩; exact ⟨r + s, add_pos p q, by rw [add_smul, add_assoc]⟩
  up a := ⟨_, 1, one_pos, rfl⟩
  down a := ⟨a - (1 : ℝ) • 1, 1, one_pos, sub_add_cancel _ _⟩
  between := by
    rintro a _ ⟨r, p, rfl⟩
    exact ⟨_, ⟨r / 2, half_pos p, rfl⟩, r / 2, half_pos p, by rw [add_assoc, ← add_smul, add_halves]⟩
  apart := by
    -- if 0 and i lead to the same number, then i is real
    refine ⟨0, i, fun x k l => ?_, fun x k l => ?_⟩
    · obtain ⟨r, _, rfl⟩ := (le_iff _ _).mpr k
      obtain ⟨s, _, e⟩ := (le_iff _ _).mpr l
      exact h (r - s) (by rw [sub_smul, sub_eq_iff_eq_add, e, zero_add])
    · obtain ⟨r, _, e⟩ := (le_iff _ _).mpr k
      obtain ⟨s, _, l⟩ := (le_iff _ _).mpr l
      exact h (s - r) (by rw [sub_smul, ← l, eq_neg_of_add_eq_zero_left e]; abel)

end RealStep
end Odbas
