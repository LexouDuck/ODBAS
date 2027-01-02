import Odbas.Nary

/-! Properties of an operation on any number of elements that is not defined for every list: the sum of
numbers from 0 to 1 can be more than 1, and there is no intersection of no sets at all. `op l a` says that
the result for the list `l` is defined, and is `a`. The conventions are those of `Odbas/Partial.lean`. -/

namespace Odbas.PartialNary
variable {S : Type u} (op : List S → S → Prop)

abbrev Closed : Prop := ∀ l, l ≠ [] → ∃ b, op l b
/-- There is never more than one result. -/
abbrev WellDefined : Prop := ∀ l m x y, l = m → op l x → op m y → x = y
/-- Wherever `e` is added to a list, it changes nothing. -/
abbrev Neutral (e : S) : Prop :=
  (∀ a, op [a, e] a ∧ op [e, a] a) ∧ ∀ l m v, l ++ m ≠ [] → (op (l ++ e :: m) v ↔ op (l ++ m) v)
abbrev Unital : Prop := Unique fun e => Neutral op e
abbrev Inversible : Prop := ∃ e, Neutral op e ∧ ∀ a, ∃ b, op [a, b] e ∧ op [b, a] e
abbrev Cancellative : Prop := ∀ l m a b x, op (l ++ a :: m) x → op (l ++ b :: m) x → a = b
abbrev Associative : Prop :=
  ∀ l m k v, m ≠ [] → ((∃ x, op m x ∧ op (l ++ x :: k) v) ↔ op (l ++ m ++ k) v)
abbrev Preassociative : Prop := ∀ l m n k, m ≠ [] → n ≠ [] → (∀ v, op m v ↔ op n v) →
  ∀ v, op (l ++ m ++ k) v ↔ op (l ++ n ++ k) v
/-- It is about the parts that have a result. -/
abbrev BarycentricallyAssociative : Prop := ∀ l m k b, m ≠ [] → op m b →
  ∀ v, op (l ++ List.replicate m.length b ++ k) v ↔ op (l ++ m ++ k) v
/-- It is about the grids where each row and each column has a result. -/
abbrev Medial : Prop := ∀ (m n : Nat) (a : Fin (m + 1) → Fin (n + 1) → S) (r : Fin (m + 1) → S) (c : Fin (n + 1) → S),
  (∀ i, op (List.ofFn fun j => a i j) (r i)) → (∀ j, op (List.ofFn fun i => a i j) (c j)) →
  ∀ v, op (List.ofFn r) v ↔ op (List.ofFn c) v
abbrev Cyclic : Prop := ∀ a l v, op (a :: l) v ↔ op (l ++ [a]) v
abbrev TotallySymmetric : Prop := ∀ l m, l ≠ [] → m ≠ [] → (∀ a, a ∈ l ↔ a ∈ m) → ∀ v, op l v ↔ op m v
abbrev ReplicationInvariant : Prop := ∀ l n, l ≠ [] → ∀ v, op (List.replicate (n + 1) l).flatten v ↔ op l v
abbrev Divisible : Prop := ∀ l m b, Unique fun x => op (l ++ x :: m) b
abbrev Conservative : Prop := ∀ l, l ≠ [] → ∃ v, op l v ∧ v ∈ l
abbrev Conical : Prop := ∃ e, Neutral op e ∧ ∀ l, l ≠ [] → op l e → ∀ a ∈ l, a = e
abbrev NearUnanimity : Prop :=
  ∀ a b m n, 2 ≤ m + n → op (List.replicate m a ++ b :: List.replicate n a) a
abbrev Malcev : Prop := ∀ a b, op [a, a, b] b ∧ op [b, a, a] b
abbrev Flexible : Prop := ∀ a b v, (∃ x, op [a, b] x ∧ op [x, a] v) ↔ ∃ x, op [b, a] x ∧ op [a, x] v
abbrev Commutative : Prop := ∀ (l m : List S) (v : S), l.Perm m → (op l v ↔ op m v)
abbrev Anticommutative : Prop :=
  ∃ e, Neutral op e ∧ ∀ a b, ∃ x y, op [a, b] x ∧ op [b, a] y ∧ op [x, y] e
abbrev Absorbant : Prop := ∃ z, ∀ l, z ∈ l → op l z
abbrev Idempotent : Prop := ∀ a n, op (List.replicate (n + 1) a) a

/-! Where it is defined everywhere, these say the same as those of `Odbas/Nary.lean`. -/

section
variable (f : List S → S)
/-- An operation that is defined everywhere, given by its results. -/
abbrev results (l : List S) (a : S) : Prop := f l = a

theorem closed : Closed (results f) ↔ Nary.Closed f := Iff.rfl
theorem wellDefined : WellDefined (results f) ↔ Nary.WellDefined f :=
  ⟨fun h l m e => h l m _ _ e rfl rfl, fun h l m _ _ e k n => k.symm.trans ((h l m e).trans n)⟩
theorem neutral (e : S) : Neutral (results f) e ↔ Nary.Neutral f e :=
  and_congr_right fun _ => ⟨fun h l m n => (h l m _ n).mpr rfl, fun h l m _ n => by rw [results, h l m n]⟩
theorem unital : Unital (results f) ↔ Nary.Unital f := by simp only [Unital, Nary.Unital, neutral]
theorem inversible : Inversible (results f) ↔ Nary.Inversible f := by
  simp only [Inversible, Nary.Inversible, neutral]
theorem cancellative : Cancellative (results f) ↔ Nary.Cancellative f :=
  ⟨fun h l m a b e => h l m a b _ rfl e.symm, fun h l m a b _ e k => h l m a b (e.trans k.symm)⟩
theorem associative : Associative (results f) ↔ Nary.Associative f :=
  ⟨fun h l m k n => ((h l m k _ n).mpr rfl).elim fun _ ⟨e, i⟩ => by rw [results] at e; rw [e]; exact i,
    fun h l m k v n => ⟨fun ⟨x, e, i⟩ => by rw [results] at e; rw [results, ← h l m k n, e]; exact i,
      fun e => ⟨_, rfl, (h l m k n).trans e⟩⟩⟩
theorem flexible : Flexible (results f) ↔ Nary.Flexible f := by
  simp only [Flexible, results, exists_eq_left']
  exact ⟨fun h a b => (h a b _).mpr rfl, fun h a b v => by rw [h a b]⟩
theorem commutative : Commutative (results f) ↔ Nary.Commutative f :=
  ⟨fun h l m p => (h l m _ p).mpr rfl, fun h l m _ p => by rw [results, h l m p]⟩
theorem anticommutative : Anticommutative (results f) ↔ Nary.Anticommutative f := by
  simp [Anticommutative, Nary.Anticommutative, neutral]
theorem absorbant : Absorbant (results f) ↔ Nary.Absorbant f := Iff.rfl
theorem idempotent : Idempotent (results f) ↔ Nary.Idempotent f := Iff.rfl
end

end Odbas.PartialNary
