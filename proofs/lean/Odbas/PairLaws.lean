import Odbas.Binary

/-! Operations where two elements a and b only give ab and ba besides: then, they are diassociative. -/

namespace Odbas.PairLaws
open Binary
variable {S : Type u} {op : S → S → S}

/-- Whatever comes after the first two does not matter: (ab)a = ab, and the others like it. -/
theorem first_two (i : ∀ a, op a a = a) (l : ∀ a b, op a (op a b) = op a b) (m : ∀ a b, op a (op b a) = op a b)
    (r : ∀ a b, op (op a b) a = op a b) (s : ∀ a b, op (op a b) b = op a b) (t : ∀ a b, op (op a b) (op b a) = op a b) :
    Diassociative op := fun a b x y z hx hy hz => by
  have all : ∀ x, Generated op a b x → x = a ∨ x = b ∨ x = op a b ∨ x = op b a := fun x h => by
    induction h with
    | left => exact .inl rfl
    | right => exact .inr (.inl rfl)
    | both _ _ p q => rcases p with rfl | rfl | rfl | rfl <;> rcases q with rfl | rfl | rfl | rfl <;> simp [i, l, m, r, s, t]
  rcases all x hx with rfl | rfl | rfl | rfl <;> rcases all y hy with rfl | rfl | rfl | rfl <;>
    rcases all z hz with rfl | rfl | rfl | rfl <;> simp [i, l, m, r, s, t]
/-- Together with a and b, ab is the only other one. -/
theorem commutative (i : ∀ a, op a a = a) (c : ∀ a b, op a b = op b a) (l : ∀ a b, op a (op a b) = op a b) : Diassociative op :=
  fun a b x y z hx hy hz => by
  have l' (a b) : op b (op a b) = op a b := by rw [c a b]; exact l b a
  have r (a b) : op (op a b) a = op a b := by rw [c, l]
  have r' (a b) : op (op a b) b = op a b := by rw [c, l']
  have d : op b a = op a b := c b a
  have all : ∀ x, Generated op a b x → x = a ∨ x = b ∨ x = op a b := fun x h => by
    induction h with
    | left => exact .inl rfl
    | right => exact .inr (.inl rfl)
    | both _ _ p q => rcases p with rfl | rfl | rfl <;> rcases q with rfl | rfl | rfl <;> simp [i, l, l', r, r', d]
  rcases all x hx with rfl | rfl | rfl <;> rcases all y hy with rfl | rfl | rfl <;>
    rcases all z hz with rfl | rfl | rfl <;> simp [i, l, l', r, r', d]
/-- From right to left. -/
theorem flip (h : Diassociative op) : Diassociative fun a b => op b a := fun a b x y z hx hy hz => by
  have all : ∀ x, Generated (fun a b => op b a) a b x → Generated op a b x := fun x h => by
    induction h with
    | left => exact .left
    | right => exact .right
    | both _ _ p q => exact .both q p
  exact (h a b z y x (all z hz) (all y hy) (all x hx)).symm

end Odbas.PairLaws
