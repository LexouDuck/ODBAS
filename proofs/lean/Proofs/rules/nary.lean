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
