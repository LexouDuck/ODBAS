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

end rules.nary
