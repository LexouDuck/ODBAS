import Odbas.Binary
import Odbas.PartialNary

/-! The maximum, the minimum, and other operations on two elements that are done all along a list, when there is
nothing to say of an empty list: there is no greatest of no numbers at all. -/

namespace Odbas.Reduce
variable {S : Type u}

/-- `((a₀ ○ a₁) ○ a₂) ○ …`, and no result for an empty list. -/
def of (f : S → S → S) : List S → S → Prop
  | [], _ => False
  | a :: l, c => l.foldl f a = c

open PartialNary
variable {f : S → S → S}

theorem one (a : S) : of f [a] a := rfl
theorem two (a b : S) : of f [a, b] (f a b) := rfl
theorem closed : Closed (of f) := fun l h => match l with
  | [] => absurd rfl h
  | _ :: _ => ⟨_, rfl⟩
theorem wellDefined : WellDefined (of f) := fun l _ _ _ e h k => by
  subst e; cases l with
  | nil => exact h.elim
  | cons a l => exact h.symm.trans k
theorem nonempty {l : List S} {v : S} (h : of f l v) : l ≠ [] := fun e => by subst e; exact h

section
variable (assoc : Binary.Associative f)
include assoc
theorem start (a b : S) (l : List S) : l.foldl f (f a b) = f a (l.foldl f b) := by
  induction l generalizing b with
  | nil => rfl
  | cons c l ih => rw [List.foldl_cons, List.foldl_cons, assoc, ih]
/-- A list in two parts that are not empty. -/
theorem append {l m : List S} {v : S} (hl : l ≠ []) (hm : m ≠ []) :
    of f (l ++ m) v ↔ ∃ x y, of f l x ∧ of f m y ∧ f x y = v := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l => cases m with
    | nil => exact absurd rfl hm
    | cons b m =>
      show (l ++ b :: m).foldl f a = v ↔ _
      rw [List.foldl_append, List.foldl_cons, start assoc]
      exact ⟨fun h => ⟨_, _, rfl, rfl, h⟩, fun ⟨_, _, h, k, e⟩ => by rw [← e, ← show _ = _ from h, ← show _ = _ from k]⟩
theorem cons {a v : S} {l : List S} (hl : l ≠ []) : of f (a :: l) v ↔ ∃ y, of f l y ∧ f a y = v :=
  (append assoc (l := [a]) (List.cons_ne_nil _ _) hl).trans
    ⟨fun ⟨_, y, e, h, k⟩ => ⟨y, h, by rw [← k, ← show _ = _ from e]; rfl⟩, fun ⟨y, h, k⟩ => ⟨a, y, rfl, h, k⟩⟩
theorem associative : Associative (of f) := fun l m k v hm => by
  have key : ∀ k v, (∃ x, of f m x ∧ of f (x :: k) v) ↔ of f (m ++ k) v := fun k v => by
    cases k with
    | nil => rw [List.append_nil]; exact ⟨fun ⟨x, h, e⟩ => by rw [← show x = v from e]; exact h, fun h => ⟨v, h, rfl⟩⟩
    | cons b k =>
      have hk : b :: k ≠ [] := fun h => nomatch h
      rw [append assoc hm hk]
      constructor
      · rintro ⟨x, h, e⟩; obtain ⟨y, i, j⟩ := (cons assoc hk).mp e; exact ⟨x, y, h, i, j⟩
      · rintro ⟨x, y, h, i, j⟩; exact ⟨x, h, (cons assoc hk).mpr ⟨y, i, j⟩⟩
  cases l with
  | nil => exact key k v
  | cons a l =>
    have hl : a :: l ≠ [] := fun h => nomatch h
    have hn : m ++ k ≠ [] := by simp [hm]
    rw [List.append_assoc, append assoc hl hn]
    constructor
    · rintro ⟨x, h, e⟩
      obtain ⟨y, z, i, j, e⟩ := (append assoc hl (List.cons_ne_nil _ _)).mp e
      exact ⟨y, z, i, (key k z).mp ⟨x, h, j⟩, e⟩
    · rintro ⟨y, z, i, j, e⟩
      obtain ⟨x, h, j⟩ := (key k z).mpr j
      exact ⟨x, h, (append assoc hl (List.cons_ne_nil _ _)).mpr ⟨y, z, i, j, e⟩⟩
theorem commutative (comm : Binary.Commutative f) : Commutative (of f) := fun l m v h => by
  have swap {l m : List S} (h : l.Perm m) : ∀ v, of f l v → of f m v := by
    induction h with
    | nil => exact fun _ h => h
    | @cons a l m p ih =>
      intro v h
      cases l with
      | nil => rw [List.nil_perm.mp p]; exact h
      | cons b l =>
        obtain ⟨y, i, j⟩ := (cons assoc (List.cons_ne_nil _ _)).mp h
        have hm : m ≠ [] := fun e => by rw [e] at p; exact nomatch List.perm_nil.mp p
        exact (cons assoc hm).mpr ⟨y, ih y i, j⟩
    | swap a b l => exact fun v (h : l.foldl f (f b a) = v) => show l.foldl f (f a b) = v from comm a b ▸ h
    | trans _ _ h k => exact fun v i => k v (h v i)
  exact ⟨swap h v, swap h.symm v⟩
theorem idempotent (i : Binary.Idempotent f) : Idempotent (of f) := fun a n => by
  induction n with
  | zero => rfl
  | succ n ih => exact (cons assoc (by simp)).mpr ⟨a, ih, i a⟩
theorem neutral {e : S} (h : Binary.Neutral f e) : Neutral (of f) e := by
  refine ⟨fun a => ⟨(h a).1, (h a).2⟩, fun l m v n => ?_⟩
  have single (m : List S) (v : S) (hm : m ≠ []) : of f (e :: m) v ↔ of f m v := by
    rw [cons assoc hm]; exact ⟨fun ⟨y, i, j⟩ => by rw [← j, (h y).2]; exact i, fun i => ⟨v, i, (h v).2⟩⟩
  cases l with
  | nil => exact single m v n
  | cons a l =>
    have hl : a :: l ≠ [] := fun h => nomatch h
    cases m with
    | nil =>
      rw [append assoc hl (List.cons_ne_nil _ _), List.append_nil]
      exact ⟨fun ⟨x, y, i, j, k⟩ => by rw [← k, ← show e = y from j, (h x).1]; exact i, fun i => ⟨v, e, i, rfl, (h v).1⟩⟩
    | cons b m =>
      have hm : b :: m ≠ [] := fun h => nomatch h
      rw [append assoc hl (List.cons_ne_nil _ _), append assoc hl hm]
      exact exists_congr fun x => exists_congr fun y => and_congr_right fun _ => and_congr_left fun _ => single _ _ hm
theorem unital : Binary.Unital f → Unital (of f) := fun ⟨e, h, _⟩ =>
  ⟨e, neutral assoc h, fun g k => ((h g).2.symm.trans (k.1 e).1)⟩
theorem conical {e : S} (h : Binary.Neutral f e) (c : ∀ a b, f a b = e → a = e ∧ b = e) : Conical (of f) := by
  refine ⟨e, neutral assoc h, fun l => ?_⟩
  induction l with
  | nil => exact fun h => absurd rfl h
  | cons a l ih =>
    intro _ k b hb
    cases l with
    | nil => rw [List.mem_singleton.mp hb]; exact k
    | cons d l =>
      obtain ⟨y, i, j⟩ := (cons assoc (List.cons_ne_nil _ _)).mp k
      obtain ⟨rfl, rfl⟩ := c _ _ j
      rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · exact ih (List.cons_ne_nil _ _) i b hb
theorem absorbant {z : S} (h : ∀ a, f a z = z ∧ f z a = z) : Absorbant (of f) := ⟨z, fun l => by
  induction l with
  | nil => exact fun h => nomatch h
  | cons a l ih =>
    intro m
    cases l with
    | nil => exact (List.mem_singleton.mp m).symm
    | cons b l =>
      have hl : b :: l ≠ [] := fun h => nomatch h
      refine (cons assoc hl).mpr ?_
      rcases List.mem_cons.mp m with rfl | m
      · obtain ⟨y, i⟩ := closed (f := f) _ hl; exact ⟨y, i, (h y).2⟩
      · exact ⟨z, ih m, (h a).1⟩⟩
theorem conservative (h : Binary.Conservative f) : Conservative (of f) := fun l => by
  induction l with
  | nil => exact fun h => absurd rfl h
  | cons a l ih =>
    intro _
    cases l with
    | nil => exact ⟨a, rfl, .head _⟩
    | cons b l =>
      have hl : b :: l ≠ [] := fun h => nomatch h
      obtain ⟨y, i, j⟩ := ih hl
      refine ⟨f a y, (cons assoc hl).mpr ⟨y, i, rfl⟩, ?_⟩
      rcases h a y with e | e <;> rw [e]
      · exact .head _
      · exact .tail _ j
end

/-! What fails for two elements also fails for more. -/

theorem not_unital (h : ¬ Binary.Unital f) : ¬ Unital (of f) := fun ⟨e, k, _⟩ =>
  h ⟨e, k.1, fun g m => (((k.1 g).2 : f e g = g).symm.trans (m e).1)⟩
theorem not_inversible (h : ¬ Binary.Inversible f) : ¬ Inversible (of f) := fun ⟨e, k, i⟩ =>
  h ⟨e, k.1, i⟩
theorem not_cancellative (h : ¬ Binary.LeftCancellative f) : ¬ Cancellative (of f) := fun k =>
  h fun a b c e => k [a] [] b c (f a b) rfl e.symm
theorem not_anticommutative (h : ¬ Binary.Unital f) : ¬ Anticommutative (of f) := fun ⟨e, k, _⟩ =>
  h ⟨e, k.1, fun g m => (((k.1 g).2 : f e g = g).symm.trans (m e).1)⟩
theorem not_anticommutative_of {a b : S} (i : f a a = a) (j : f b b = b) (n : a ≠ b) : ¬ Anticommutative (of f) := fun ⟨e, _, k⟩ => by
  have all (a : S) (i : f a a = a) : a = e := by
    obtain ⟨x, y, h, h', k⟩ := k a a
    have h : f a a = x := h
    have h' : f a a = y := h'
    have k : f x y = e := k
    rw [← h, ← h', i, i] at k; exact k
  exact n ((all a i).trans (all b j).symm)
theorem not_absorbant (h : ¬ Binary.Absorbant f) : ¬ Absorbant (of f) := fun ⟨z, k⟩ =>
  h ⟨z, fun a => ⟨k [a, z] (.tail _ (.head _)), k [z, a] (.head _)⟩⟩
theorem not_conical (h : ¬ Binary.Unital f) : ¬ Conical (of f) := fun ⟨e, k, _⟩ =>
  h ⟨e, k.1, fun g m => (((k.1 g).2 : f e g = g).symm.trans (m e).1)⟩
/-- One element can change the result. -/
theorem not_nearUnanimity {a b : S} (h : f (f a a) b ≠ a) : ¬ NearUnanimity (of f) := fun k => h (k a b 2 0 (Nat.le_refl 2))
theorem not_malcev {a b : S} (h : f (f a a) b ≠ b) : ¬ Malcev (of f) := fun k => h (k a b).1

end Odbas.Reduce
