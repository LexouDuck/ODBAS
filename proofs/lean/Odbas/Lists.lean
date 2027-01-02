import Odbas.Nary

/-! An operation `f` on two elements that is associative, commutative and has a neutral element, done
all along a list, as + is for ∑. What holds for the whole lists comes from what holds for two elements. -/

namespace Odbas.Lists
open Nary

structure Folds {S : Type u} (op : List S → S) (f : S → S → S) (e : S) : Prop where
  nil : op [] = e
  cons (a : S) (l : List S) : op (a :: l) = f a (op l)
  assoc (a b c : S) : f (f a b) c = f a (f b c)
  comm (a b : S) : f a b = f b a
  neutral (a : S) : f a e = a

variable {S : Type u} {op : List S → S} {f : S → S → S} {e : S} (F : Folds op f e)
include F

theorem one (a : S) : op [a] = a := by rw [F.cons, F.nil, F.neutral]
theorem two (a b : S) : op [a, b] = f a b := by rw [F.cons, one F]
theorem append (l m : List S) : op (l ++ m) = f (op l) (op m) := by
  induction l with
  | nil => rw [List.nil_append, F.nil, F.comm, F.neutral]
  | cons a l ih => rw [List.cons_append, F.cons, F.cons, ih, F.assoc]

theorem closed : Closed op := fun _ _ => ⟨_, rfl⟩
theorem wellDefined : WellDefined op := fun _ _ h => by rw [h]
theorem associative : Associative op := fun l m k _ => by
  rw [append F, F.cons, append F, append F, F.assoc]
theorem flexible : Flexible op := fun a b => by simp only [two F, F.assoc]
theorem commutative : Commutative op := fun l m h => by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [F.cons, F.cons, ih]
  | swap a b l => rw [F.cons, F.cons, F.cons, F.cons, ← F.assoc, F.comm b a, F.assoc]
  | trans _ _ h k => exact h.trans k
theorem neutral : Neutral op e :=
  ⟨fun a => ⟨by rw [two F, F.neutral], by rw [two F, F.comm, F.neutral]⟩, fun l m _ => by
    rw [append F, F.cons, F.comm e, F.neutral, append F]⟩
theorem only {g : S} (h : Neutral op g) : g = e := ((neutral F).1 g).2.symm.trans (h.1 e).1
theorem unital : Unital op := ⟨e, neutral F, fun _ => only F⟩

theorem inversible (h : ∀ a, ∃ b, f a b = e) : Inversible op := ⟨e, neutral F, fun a => by
  obtain ⟨b, h⟩ := h a; exact ⟨b, by rw [two F, h], by rw [two F, F.comm, h]⟩⟩
theorem not_inversible {a : S} (h : ∀ b, f a b ≠ e) : ¬ Inversible op := fun ⟨g, n, i⟩ => by
  obtain ⟨b, i, _⟩ := i a; rw [two F, only F n] at i; exact h b i
theorem cancellative (h : ∀ a b c, f a b = f a c → b = c) : Cancellative op := fun l m a b k => by
  rw [append F, append F, F.cons, F.cons] at k
  have k := h _ _ _ k
  rw [F.comm a, F.comm b] at k; exact h _ _ _ k
theorem not_cancellative {a b c : S} (h : f a b = f a c) (n : b ≠ c) : ¬ Cancellative op := fun k =>
  n (k [a] [] b c (by rw [List.cons_append, List.cons_append, List.nil_append, List.nil_append,
    two F, two F, h]))
omit F in
/-- An operation on two elements, done from the last one to the first one. -/
theorem folds (assoc : ∀ a b c, f (f a b) c = f a (f b c)) (comm : ∀ a b, f a b = f b a) (neutral : ∀ a, f a e = a) :
    Folds (List.foldr f e) f e := ⟨rfl, fun _ _ => rfl, assoc, comm, neutral⟩
theorem absorbant {z : S} (h : ∀ a, f z a = z) : Absorbant op := ⟨z, fun l m => by
  induction l with
  | nil => cases m
  | cons a l ih =>
    rw [F.cons]
    cases m with
    | head => exact h _
    | tail _ m => rw [ih m, F.comm, h]⟩
theorem not_absorbant (h : ∀ z, ∃ a, f z a ≠ z) : ¬ Absorbant op := fun ⟨z, k⟩ => by
  obtain ⟨a, h⟩ := h z
  exact h ((two F z a).symm.trans (k [z, a] (.head _)))
theorem idempotent (h : ∀ a, f a a = a) : Idempotent op := fun a n => by
  induction n with
  | zero => exact one F a
  | succ n ih => rw [List.replicate_succ, F.cons, ih, h]
theorem not_idempotent {a : S} (h : f a a ≠ a) : ¬ Idempotent op := fun k =>
  h ((two F a a).symm.trans (k a 1))
theorem anticommutative (h : ∀ a b, f (f a b) (f b a) = e) : Anticommutative op :=
  ⟨e, neutral F, fun a b => by rw [two F, two F, two F, h]⟩
theorem not_anticommutative {a b : S} (h : f (f a b) (f b a) ≠ e) : ¬ Anticommutative op :=
  fun ⟨g, n, k⟩ => by
    have := k a b; rw [two F, two F, two F, only F n] at this; exact h this

theorem conical (h : ∀ a b, f a b = e → a = e ∧ b = e) : Conical op := ⟨e, neutral F, fun l => by
  induction l with
  | nil => exact fun h => absurd rfl h
  | cons a l ih =>
    intro _ k b hb
    rw [F.cons] at k
    obtain ⟨rfl, k⟩ := h _ _ k
    rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · exact ih (List.ne_nil_of_mem hb) k b hb⟩
theorem not_conical {a b : S} (h : f a b = e) (n : a ≠ e) : ¬ Conical op := fun ⟨g, m, k⟩ => by
  obtain rfl := only F m
  exact n (k [a, b] (List.cons_ne_nil _ _) ((two F a b).trans h) a (.head _))
theorem conservative (h : ∀ a b, f a b = a ∨ f a b = b) : Conservative op := fun l => by
  induction l with
  | nil => exact fun h => absurd rfl h
  | cons a l ih =>
    intro _
    cases l with
    | nil => rw [one F]; exact .head _
    | cons b l =>
      rw [F.cons]
      rcases h a (op (b :: l)) with h | h <;> rw [h]
      · exact .head _
      · exact .tail _ (ih (List.cons_ne_nil _ _))
theorem not_conservative {a b : S} (h : f a b ≠ a) (k : f a b ≠ b) : ¬ Conservative op := fun c => by
  have := c [a, b] (List.cons_ne_nil _ _)
  rw [two F] at this
  rcases List.mem_cons.mp this with i | i
  · exact h i
  · exact k (List.mem_singleton.mp i)
theorem not_replicationInvariant {a : S} (h : f a a ≠ a) : ¬ ReplicationInvariant op := fun k => by
  have : op [a, a] = op [a] := k [a] 1 (List.cons_ne_nil _ _)
  rw [two F, one F] at this; exact h this
theorem not_nearUnanimity {a b : S} (h : f a (f a b) ≠ a) : ¬ NearUnanimity op := fun k => by
  have : op [a, a, b] = a := k a b 2 0 (Nat.le_refl 2)
  rw [F.cons, two F] at this; exact h this
theorem malcev (h : ∀ a b, f a (f a b) = b) : Malcev op := fun a b =>
  ⟨by rw [F.cons, two F, h], by rw [F.cons, two F, F.comm b, F.assoc, h]⟩
theorem not_malcev {a b : S} (h : f a (f a b) ≠ b) : ¬ Malcev op := fun k => by
  have := (k a b).1
  rw [F.cons, two F] at this; exact h this

/-- When `a ○ a = a`, only which elements there are matters. -/
theorem same (i : ∀ a, f a a = a) {l m : List S} (h : ∀ a, a ∈ l ↔ a ∈ m) : op l = op m := by
  have one (a : S) (l : List S) (h : a ∈ l) : f a (op l) = op l := by
    induction l with
    | nil => cases h
    | cons b l ih =>
      rw [F.cons]
      rcases List.mem_cons.mp h with rfl | h
      · rw [← F.assoc, i]
      · rw [← F.assoc, F.comm a, F.assoc, ih h]
  have all (l m : List S) (h : ∀ a ∈ l, a ∈ m) : f (op l) (op m) = op m := by
    induction l with
    | nil => rw [F.nil, F.comm, F.neutral]
    | cons a l ih => rw [F.cons, F.assoc, ih fun b k => h b (.tail _ k), one a m (h a (.head _))]
  rw [← all m l fun a => (h a).mpr, F.comm, all l m fun a => (h a).mp]

end Odbas.Lists
