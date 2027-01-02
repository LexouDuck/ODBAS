import Odbas.Nary

/-! Concatenation of any number of lists: what there is in all of them, one after the other. -/

namespace Odbas.Flatten
open Nary
variable {A : Type u}

theorem closed : Closed (List.flatten : List (List A) → List A) := fun _ _ => ⟨_, rfl⟩
theorem wellDefined : WellDefined (List.flatten : List (List A) → List A) := fun _ _ h => by rw [h]
theorem associative : Associative (List.flatten : List (List A) → List A) := fun _ _ _ _ => by simp
theorem neutral : Neutral (List.flatten : List (List A) → List A) [] := ⟨fun a => by simp, fun l m _ => by simp⟩
theorem only {g : List A} (h : Neutral (List.flatten : List (List A) → List A) g) : g = [] := by
  simpa using (h.1 []).1
theorem unital : Unital (List.flatten : List (List A) → List A) := ⟨[], neutral, fun _ => only⟩
theorem cancellative : Cancellative (List.flatten : List (List A) → List A) := fun l m a b h => by
  simpa using h
theorem conical : Conical (List.flatten : List (List A) → List A) :=
  ⟨[], neutral, fun _ _ h a m => List.flatten_eq_nil_iff.mp h a m⟩

/-! What fails as soon as there is a symbol. -/

theorem not_absorbant (a : A) : ¬ Absorbant (List.flatten : List (List A) → List A) := fun ⟨z, h⟩ => by
  simpa using congrArg List.length (h [z, [a]] (.head _))
theorem not_idempotent (a : A) : ¬ Idempotent (List.flatten : List (List A) → List A) := fun h => by
  simpa using congrArg List.length (h [a] 1)
theorem not_replicationInvariant (a : A) : ¬ ReplicationInvariant (List.flatten : List (List A) → List A) := fun h => by
  simpa using congrArg List.length (h [[a]] 1 (List.cons_ne_nil _ _))
theorem not_anticommutative (a : A) : ¬ Anticommutative (List.flatten : List (List A) → List A) := fun ⟨e, n, h⟩ => by
  cases only n; simpa using h [a] [a]
theorem not_inversible (a : A) : ¬ Inversible (List.flatten : List (List A) → List A) := fun ⟨e, n, h⟩ => by
  cases only n; obtain ⟨b, h, _⟩ := h [a]; simpa using h
theorem not_nearUnanimity (a : A) : ¬ NearUnanimity (List.flatten : List (List A) → List A) := fun h => by
  simpa using congrArg List.length (h [a] [] 2 0 (Nat.le_refl 2))
theorem not_malcev (a : A) : ¬ Malcev (List.flatten : List (List A) → List A) := fun h => by
  simpa using congrArg List.length (h [a] []).1

/-! With only one symbol, a list is only a length. -/

theorem commutative [Subsingleton A] : Commutative (List.flatten : List (List A) → List A) := fun l m h => by
  have same : ∀ l m : List A, l.length = m.length → l = m := fun l => by
    induction l with
    | nil => intro m h; cases m with
      | nil => rfl
      | cons _ _ => cases h
    | cons a l ih => intro m h; cases m with
      | nil => cases h
      | cons b m => rw [Subsingleton.elim a b, ih m (Nat.succ.inj h)]
  exact same _ _ (h.flatten.length_eq)
theorem not_commutative {a b : A} (n : a ≠ b) : ¬ Commutative (List.flatten : List (List A) → List A) := fun h =>
  n (by simpa using (List.cons.inj (h [[a], [b]] [[b], [a]] (.swap _ _ _))).1)
theorem not_medial {a b : A} (n : a ≠ b) : ¬ Medial (List.flatten : List (List A) → List A) := fun h => by
  have := h 1 1 fun i j => if i = 0 ∧ j = 1 then [a] else if i = 1 ∧ j = 0 then [b] else []
  simp [List.ofFn_succ] at this
  exact n this.1

end Odbas.Flatten
