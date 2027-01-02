import Odbas.Binary
import Odbas.Partial

/-! An element combined with itself again and again, and what two elements give together. -/

namespace Odbas.Repeats
variable {S : Type u}

section
open Binary
variable {op : S → S → S}
/-- One element comes back to e. -/
theorem torsion {e : S} (a : S) (n : Nat) (N : Neutral op e) (h : power op a n = e) (ne : a ≠ e) : ¬ TorsionFree op := fun ⟨_, k, t⟩ => by
  obtain rfl : e = _ := (k e).2.symm.trans (N _).1
  exact ne (t a n h)
/-- A product is only e when both parts are. -/
theorem conical {e : S} (N : Neutral op e) (h : ∀ a b, op a b = e → b = e) : TorsionFree op := ⟨e, N, fun a n => by
  cases n with
  | zero => exact id
  | succ n => exact h _ _⟩
/-- Flexible, and both alternative: what a product of three among two elements needs. -/
theorem diassociative_of_pair (h : ∀ a b x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) → op (op x y) z = op x (op y z))
    (c : ∀ a b x y, (x = a ∨ x = b) → (y = a ∨ y = b) → op x y = a ∨ op x y = b) : Diassociative op := fun a b x y z hx hy hz => by
  have all : ∀ x, Generated op a b x → x = a ∨ x = b := fun x g => by
    induction g with
    | left => exact .inl rfl
    | right => exact .inr rfl
    | both _ _ p q => exact c a b _ _ p q
  exact h a b x y z (all x hx) (all y hy) (all z hz)
end

section
open Partial
variable {op : S → S → S → Prop}
theorem not_closed (h : ¬ Closed op) : ¬ LeftInvolutory op := fun k => h fun a b => (k a b).imp fun _ h => h.1
theorem not_unital (w : WellDefined op) (h : ¬ Unital op) : ¬ TorsionFree op := fun ⟨e, N, _⟩ =>
  h ⟨e, N, fun f M => w _ _ _ _ _ _ rfl rfl (N f).2 (M e).1⟩
theorem partial_conical {e : S} (N : Neutral op e) (h : ∀ a b, op a b e → b = e) : TorsionFree op := ⟨e, N, fun a n => by
  cases n with
  | zero => exact fun h => h.symm
  | succ n => exact fun ⟨_, _, k⟩ => h _ _ k⟩
theorem partial_torsion {e : S} (w : WellDefined op) (a : S) (n : Nat) (N : Neutral op e) (h : Power op a n e) (ne : a ≠ e) : ¬ TorsionFree op := fun ⟨f, k, t⟩ => by
  obtain rfl : f = e := w _ _ _ _ _ _ rfl rfl (N f).2 (k e).1
  exact ne (t a n h)
theorem associative (h : Associative op) : Diassociative op := fun _ _ x y z _ _ _ v => h x y z v
theorem not_flexible (h : ¬ Flexible op) : ¬ Diassociative op := fun k => h fun a b v => k a b a b a .left .right .left v
theorem not_left_alternative (h : ¬ LeftAlternative op) : ¬ Diassociative op := fun k => h fun a b v => k a b a a b .left .left .right v

/-- Some elements that never give any other. -/
theorem not_complete (P : S → Prop) {z b : S} (hz : P z) (closed : ∀ a b v, P a → P b → op a b v → P v) (hb : ¬ P b) :
    ¬ FunctionallyComplete op := fun h => by
  have all : ∀ F, Built op (n := 1) F → ∀ v, F (fun _ => z) v → P v := fun F k => by
    induction k with
    | «variable» i => rintro v rfl; exact hz
    | both _ _ p q => rintro v ⟨a, b, ha, hb, k⟩; exact closed a b v (p a ha) (q b hb) k
  exact hb (all _ (h 0 fun _ => b) b rfl)
/-- An element that only gives itself. -/
theorem not_complete_of {z b : S} (h : ∀ v, op z z v → v = z) (n : b ≠ z) : ¬ FunctionallyComplete op :=
  not_complete (· = z) rfl (by rintro _ _ v rfl rfl; exact h v) n
end

end Odbas.Repeats
