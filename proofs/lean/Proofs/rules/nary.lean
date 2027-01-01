import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Odbas.Nary

/-! What follows from what, for the operations on any number of elements. -/

namespace rules.nary
open Odbas.Nary
variable {S : Type} {x : List S → S}

theorem associative_imp_flexible (h : Associative x) : Flexible x := fun a b =>
  (h [] [a, b] [a] (by simp)).trans (h [a] [b, a] [] (by simp)).symm

private theorem unital {e : S} (n : Neutral x e) : Unital x :=
  ⟨e, n, fun g m => (n.1 g).2.symm.trans (m.1 e).1⟩
theorem inversible_imp_unital (h : Inversible x) : Unital x := h.elim fun _ h => unital h.1
theorem anticommutative_imp_unital (h : Anticommutative x) : Unital x := h.elim fun _ h => unital h.1

/-! ### Parts of a list -/

private theorem one {e : S} (n : Neutral x e) (a : S) : x [a] = a :=
  (n.2 [a] [] (by simp)).symm.trans (n.1 a).1
/-- Each part is combined on its own. -/
private theorem parts (h : Associative x) (L : List (List S)) (ne : ∀ l ∈ L, l ≠ []) :
    ∀ p, x (p ++ L.map x) = x (p ++ L.flatten) := by
  induction L with
  | nil => intro p; rfl
  | cons l L ih =>
    intro p
    have := ih (fun m k => ne m (List.mem_cons_of_mem _ k)) (p ++ [x l])
    rw [List.append_assoc, List.append_assoc] at this
    exact this.trans ((h p l L.flatten (ne l (List.mem_cons_self ..))).trans (by simp))
theorem associative_imp_preassociative (h : Associative x) : Preassociative x := fun l m n k p q e => by
  rw [← h l m k p, e, h l n k q]
private theorem associative_of_one (h : Preassociative x) (o : ∀ a, x [a] = a) : Associative x := fun l m k p => by
  have := h l [x m] m k (by simp) p (o _); simpa using this
theorem preassociative_and_idempotent_imp_associative (h : Preassociative x) (i : Idempotent x) : Associative x :=
  associative_of_one h fun a => i a 0
theorem preassociative_and_unital_imp_associative (h : Preassociative x) (u : Unital x) : Associative x :=
  u.elim fun _ k => associative_of_one h (one k.1)
theorem associative_and_idempotent_imp_barycentrically_associative (h : Associative x) (i : Idempotent x) :
    BarycentricallyAssociative x := fun l m k p => by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (fun e => p (List.length_eq_zero_iff.mp e))
  rw [← h l (List.replicate m.length (x m)) k (by simp [p]), e, i, h l m k p]
theorem barycentrically_associative_and_unital_imp_idempotent (h : BarycentricallyAssociative x) (u : Unital x) :
    Idempotent x := fun a n => by
  obtain ⟨e, k, _⟩ := u
  -- a, e, …, e has the result a
  have r : x (a :: List.replicate n e) = a := by
    induction n with
    | zero => exact one k a
    | succ n ih => exact (k.2 [a] (List.replicate n e) (by simp)).trans ih
  have := h [] (a :: List.replicate n e) [] (by simp)
  simpa [r] using this
theorem associative_and_commutative_imp_medial (h : Associative x) (c : Commutative x) : Medial x := fun m n a => by
  classical
  have rows {p q : Nat} (b : Fin (p + 1) → Fin (q + 1) → S) :
      x (List.ofFn fun i => x (List.ofFn fun j => b i j)) = x (List.ofFn fun i => List.ofFn fun j => b i j).flatten := by
    have := parts h (List.ofFn fun i => List.ofFn fun j => b i j)
      (fun l k => by obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp k; simp) []
    simpa [List.map_ofFn, Function.comp_def] using this
  rw [rows a, rows fun j i => a i j]
  refine c _ _ (List.perm_iff_count.mpr fun s => ?_)
  have count {p q : Nat} (b : Fin (p + 1) → Fin (q + 1) → S) :
      (List.ofFn fun i => List.ofFn fun j => b i j).flatten.count s = ∑ i, ∑ j, if b i j = s then 1 else 0 := by
    have row (f : Fin (q + 1) → S) : (List.ofFn f).count s = ∑ j, if f j = s then 1 else 0 := by
      rw [List.count_ofFn, Finset.card_filter]
    rw [List.count_flatten, List.map_ofFn, List.sum_ofFn]; exact Finset.sum_congr rfl fun i _ => row _
  rw [count a, count fun j i => a i j, Finset.sum_comm]

/-! ### The order, and repetitions -/

theorem commutative_imp_cyclic (h : Commutative x) : Cyclic x := fun a l => h _ _ (List.perm_append_singleton a l).symm
theorem associative_and_cyclic_imp_commutative (h : Associative x) (c : Cyclic x) : Commutative x := fun l m k => by
  have all : ∀ p, x (p ++ l) = x (p ++ m) := by
    induction k with
    | nil => intro p; rfl
    | cons a _ ih => intro p; have := ih (p ++ [a]); simpa using this
    | swap a b l =>
      intro p
      have u := h p [b, a] l (by simp)
      have v := h p [a, b] l (by simp)
      rw [show x [b, a] = x [a, b] from c b [a]] at u
      simpa using u.symm.trans v
    | trans _ _ ih jh => exact fun p => (ih p).trans (jh p)
  exact all []
theorem totally_symmetric_imp_commutative (h : TotallySymmetric x) : Commutative x := fun l m k => by
  by_cases e : l = []
  · subst e; rw [k.nil_eq]
  · exact h l m e (fun f => e (by subst f; exact k.eq_nil)) fun a => k.mem_iff
theorem associative_and_commutative_and_idempotent_imp_totally_symmetric
    (h : Associative x) (c : Commutative x) (i : Idempotent x) : TotallySymmetric x := fun l m p q k => by
  -- an element that is there already can be added
  have add {a : S} {m : List S} (k : a ∈ m) : x (a :: m) = x m := by
    obtain ⟨s, t, rfl⟩ := List.append_of_mem k
    have e : (s ++ a :: t).Perm (a :: (s ++ t)) := List.perm_middle
    rw [c _ _ (e.cons a), c _ _ e]
    have := h [] [a, a] (s ++ t) (by simp)
    rw [show x [a, a] = a from i a 1] at this
    simpa using this.symm
  have all {m : List S} : ∀ l : List S, (∀ a ∈ l, a ∈ m) → x (l ++ m) = x m := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih =>
      intro k
      rw [List.cons_append, add (List.mem_append_right l (k a (List.mem_cons_self ..)))]
      exact ih fun b n => k b (List.mem_cons_of_mem _ n)
  rw [← all l fun a n => (k a).mp n, c _ _ List.perm_append_comm, all m fun a n => (k a).mpr n]
theorem totally_symmetric_and_unital_imp_idempotent (h : TotallySymmetric x) (u : Unital x) : Idempotent x :=
  fun a n => u.elim fun _ k => (h _ [a] (by simp) (by simp) fun b => by simp).trans (one k.1 a)
theorem totally_symmetric_imp_replication_invariant (h : TotallySymmetric x) : ReplicationInvariant x := fun l n p =>
  h _ _ (by simp [p]) p fun a => by simp
theorem associative_and_idempotent_imp_replication_invariant (h : Associative x) (i : Idempotent x) :
    ReplicationInvariant x := fun l n p => by
  have := parts h (List.replicate (n + 1) l) (fun m k => List.eq_of_mem_replicate k ▸ p) []
  rw [List.map_replicate, List.nil_append, List.nil_append, i] at this; exact this.symm
theorem replication_invariant_and_unital_imp_idempotent (h : ReplicationInvariant x) (u : Unital x) : Idempotent x :=
  fun a n => u.elim fun _ k => by have := h [a] n (by simp); rw [one k.1] at this; simpa using this
theorem conservative_imp_idempotent (h : Conservative x) : Idempotent x := fun a _ =>
  List.eq_of_mem_replicate (h _ (by simp))

/-! ### Undoing -/

theorem divisible_imp_cancellative (h : Divisible x) : Cancellative x := fun l m a b e => by
  obtain ⟨y, _, u⟩ := h l m (x (l ++ b :: m)); rw [u a e, u b rfl]
theorem associative_and_inversible_imp_divisible (h : Associative x) (i : Inversible x) : Divisible x := fun l m b => by
  obtain ⟨e, n, i⟩ := i
  -- l and m can each be replaced with a single element
  have short (a : S) : x (l ++ a :: m) = x [x (e :: l), a, x (m ++ [e])] := by
    have p := h [] (e :: l) [a, x (m ++ [e])] (by simp)
    have q := h (e :: l ++ [a]) (m ++ [e]) [] (by simp)
    have r := n.2 [] (l ++ a :: m) (by simp)
    have s := n.2 (e :: l ++ a :: m) [] (by simp)
    simp only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append] at p q r s ⊢
    rw [p, q, s, r]
  obtain ⟨u, u1, u2⟩ := i (x (e :: l))
  obtain ⟨v, v1, v2⟩ := i (x (m ++ [e]))
  generalize x (e :: l) = s at *
  generalize x (m ++ [e]) = t at *
  have ends {s u t v : S} (p : x [s, u] = e) (q : x [v, t] = e) (b : S) : x [s, x [u, b, v], t] = b := by
    have i := h [s] [u, b, v] [t] (by simp)
    have j := h [] [s, u] [b, v, t] (by simp)
    have k := h [e, b] [v, t] [] (by simp)
    have w := n.2 [] [b, e] (by simp)
    simp only [List.nil_append, List.append_nil, List.cons_append] at i j k w
    rw [i, ← j, p, ← k, q, w, (n.1 b).1]
  refine ⟨x [u, b, v], ?_, fun y k => ?_⟩
  · show x (l ++ x [u, b, v] :: m) = b
    rw [short, ends u1 v2]
  · have k : x (l ++ y :: m) = b := k
    rw [← k, short, ends u2 v1]
theorem associative_and_unital_and_divisible_imp_inversible (h : Associative x) (u : Unital x) (d : Divisible x) :
    Inversible x := by
  obtain ⟨e, n, _⟩ := u
  refine ⟨e, n, fun a => ?_⟩
  obtain ⟨b, p, _⟩ := d [a] [] e
  obtain ⟨c, q, _⟩ := d [] [a] e
  have p : x [a, b] = e := p
  have q : x [c, a] = e := q
  have r := h [] [c, a] [b] (by simp)
  have s := h [c] [a, b] [] (by simp)
  simp only [List.nil_append, List.append_nil, List.cons_append] at r s
  rw [q, (n.1 b).2] at r; rw [p, (n.1 c).1] at s
  exact ⟨b, p, by rw [r, ← s, q]⟩
theorem conical_imp_unital : Conical x → Unital x := fun ⟨_, n, _⟩ => unital n
theorem conical_and_inversible_imp_idempotent : Conical x → Inversible x → Idempotent x := fun ⟨e, n, c⟩ ⟨f, m, i⟩ a k => by
  obtain rfl : e = f := (m.1 e).1.symm.trans (n.1 f).2
  obtain ⟨b, p, _⟩ := i a
  rw [c [a, b] (by simp) p a (by simp)]
  induction k with
  | zero => exact one n e
  | succ k ih => exact (n.2 [] (List.replicate (k + 1) e) (by simp)).trans ih

/-! ### When the element is the only one

For the `only_when` of `data/properties.toml`: when two elements do what the property says of one, they are
the same. -/

theorem only_absorbant : ∀ y z, (∀ l, y ∈ l → x l = y) → (∀ l, z ∈ l → x l = z) → y = z := fun y z h k =>
  (h [y, z] (by simp)).symm.trans (k [y, z] (by simp))
theorem associative_imp_only_inversible (h : Associative x) : ∀ e f, Neutral x e → Neutral x f →
    ∀ a b c, (x [a, b] = e ∧ x [b, a] = e) → (x [a, c] = f ∧ x [c, a] = f) → b = c := fun e f n m a b c p q => by
  obtain rfl : e = f := (m.1 e).1.symm.trans (n.1 f).2
  have l := h [] [b, a] [c] (by simp)
  have r := h [b] [a, c] [] (by simp)
  simp only [List.nil_append, List.append_nil, List.cons_append] at l r
  rw [p.2, (n.1 c).2] at l; rw [q.1, (n.1 b).1] at r
  exact r.trans l.symm

end rules.nary
