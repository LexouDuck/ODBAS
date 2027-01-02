import Odbas

/-! For a small set, whose elements are all in a list: a property of all its parts can be checked by trying
each of them. -/

namespace Odbas.Listed
variable {S : Type u}

/-- All the parts of a list. -/
def parts : List S → List (List S)
  | [] => [[]]
  | a :: l => parts l ++ (parts l).map (a :: ·)

theorem filter_mem (p : S → Bool) : ∀ l : List S, l.filter p ∈ parts l
  | [] => .head _
  | a :: l => by
    by_cases h : p a
    · rw [List.filter_cons_of_pos h, parts]
      exact List.mem_append_right _ (List.mem_map_of_mem (filter_mem p l))
    · rw [List.filter_cons_of_neg h, parts]
      exact List.mem_append_left _ (filter_mem p l)

theorem dedekind_complete {R : S → S → Prop} (all : List S) (complete : ∀ x, x ∈ all)
    (h : ∀ l ∈ parts all, l ≠ [] → (∃ u, ∀ z ∈ l, R z u) → ∃ u, (∀ z ∈ l, R z u) ∧ ∀ v, (∀ z ∈ l, R z v) → R u v) :
    Endorelation.DedekindComplete R := fun Z ⟨x, hx⟩ ⟨u, hu⟩ => by
  classical
  have mem (z : S) : z ∈ all.filter (fun x => decide (Z x)) ↔ Z z := by simp [complete]
  have k := h _ (filter_mem _ all) (fun e => absurd ((mem x).mpr hx) (e ▸ List.not_mem_nil)) ⟨u, fun z hz => hu z ((mem z).mp hz)⟩
  simpa only [mem] using k

end Odbas.Listed
