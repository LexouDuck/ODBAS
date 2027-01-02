import Odbas.Partial

/-! When `(a ○ b) ○ a` is not `a ○ b`, for operations that are not defined everywhere. -/

namespace Odbas.LeftRegular
open Partial
variable {S : Type u} {op : S → S → S → Prop}

/-- Two elements are enough, when the result does not stay the same. -/
theorem not_of (w : WellDefined op) {a b v : S} (h : op a b v) (k : ¬ op v a v) : ¬ Partial.LeftRegular op := fun l => by
  obtain ⟨x, p, q⟩ := (l a b v).mpr h
  rw [w a b a b x v rfl rfl p h] at q; exact k q
/-- Something that changes nothing on the right does not change `a` either. -/
theorem not_of_right (w : WellDefined op) {a r : S} (h : op a r a) (k : ¬ op a a a) : ¬ Partial.LeftRegular op := not_of w h k
theorem not_of_unital (w : WellDefined op) (u : RightUnital op) (i : ¬ Idempotent op) : ¬ Partial.LeftRegular op := fun l => i fun a => by
  obtain ⟨r, n, _⟩ := u
  obtain ⟨x, p, q⟩ := (l a r a).mpr (n a)
  rw [w a r a r x a rfl rfl p (n a)] at q; exact q
/-- When `a ○ b` is there, `(a ○ b) ○ a` has to be there too. -/
theorem not_of_none {a b v : S} (h : op a b v) (k : ∀ x c, op a b x → ¬ op x a c) : ¬ Partial.LeftRegular op := fun l => by
  obtain ⟨x, p, q⟩ := (l a b v).mpr h; exact k _ _ p q
/-- As for ∩ and ∪. -/
theorem of_semilattice (w : WellDefined op) (s : Associative op) (c : Commutative op) (i : Idempotent op) : Partial.LeftRegular op := fun a b v => by
  have key (x : S) (h : op a b x) : op x a x := by
    obtain ⟨y, p, q⟩ := (s a a b x).mp ⟨a, i a, h⟩
    rw [w a b a b y x rfl rfl p h] at q; exact (c a x x).mp q
  constructor
  · rintro ⟨x, p, q⟩; rw [w x a x a v x rfl rfl q (key x p)]; exact p
  · exact fun h => ⟨v, h, key v h⟩

end Odbas.LeftRegular
