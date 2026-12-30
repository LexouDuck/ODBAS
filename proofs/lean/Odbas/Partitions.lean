import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Basic
import Mathlib.Order.Setoid.Basic
import Mathlib.Tactic.FinCases
import Odbas.BoundedLattices

/-! The ways to split a set into parts. Mathlib writes one as a `Setoid`: the equivalence relation
"to be in the same part". One is below another when its parts are inside those of the other. The meet
cuts wherever one of the two does, and the join only where both do. -/

namespace Odbas.Partitions
variable {X : Type*}

/-- Everything is in the same part as c. -/
theorem eq_top {r : Setoid X} (c : X) (h : ∀ x, r x c) : r = ⊤ :=
  Setoid.eq_top_iff.mpr fun x y => r.trans' (h x) (r.symm' (h y))

/-- Take one element of each part of r, put these together, and leave all the others alone. -/
theorem complemented : Pair.Complemented ((· ⊔ ·) : Setoid X → Setoid X → Setoid X) (· ⊓ ·) := by
  refine ⟨⊥, ⊤, Bounded.join.neutral, Bounded.meet.neutral, fun r => ?_⟩
  let chosen (x : X) : Prop := (Quotient.mk r x).out = x
  let s : Setoid X := {
    r x y := x = y ∨ chosen x ∧ chosen y
    iseqv := by
      refine ⟨fun _ => .inl rfl, fun h => h.imp Eq.symm And.symm, ?_⟩
      rintro x y z (rfl | ⟨a, b⟩) (rfl | ⟨c, d⟩)
      exacts [.inl rfl, .inr ⟨c, d⟩, .inr ⟨a, b⟩, .inr ⟨a, d⟩] }
  have out (x : X) : r (Quotient.mk r x).out x := Quotient.exact (Quotient.out_eq _)
  have is (x : X) : chosen (Quotient.mk r x).out := by
    show (Quotient.mk r (Quotient.mk r x).out).out = _
    rw [Quotient.out_eq]
  refine ⟨s, Setoid.eq_top_iff.mpr fun x y => ?_, le_bot_iff.mp fun {x y} ⟨h, k⟩ => ?_⟩
  · have a : (r ⊔ s) (Quotient.mk r x).out x := (le_sup_left : r ≤ r ⊔ s) (out x)
    have b : (r ⊔ s) (Quotient.mk r y).out y := (le_sup_left : r ≤ r ⊔ s) (out y)
    have c : (r ⊔ s) (Quotient.mk r x).out (Quotient.mk r y).out :=
      (le_sup_right : s ≤ r ⊔ s) (.inr ⟨is x, is y⟩)
    exact (r ⊔ s).trans' ((r ⊔ s).symm' a) ((r ⊔ s).trans' c b)
  · rcases k with k | ⟨k, l⟩
    · exact k
    · have : Quotient.mk r x = Quotient.mk r y := Quotient.sound h
      exact k.symm.trans ((congrArg Quotient.out this).trans l)

/-- With one element or none, there is only one way; from two on, there are several. -/
theorem bool_ne : (⊥ : Setoid Bool) ≠ ⊤ := fun h => by
  have : (⊥ : Setoid Bool) true false := h ▸ trivial
  exact Bool.noConfusion this

instance (f : X → ℕ) (x y : X) : Decidable (Setoid.ker f x y) := inferInstanceAs (Decidable (f x = f y))
theorem meet_ker {f g : X → ℕ} (h : ∀ x y, f x = f y → g x = g y → x = y) :
    Setoid.ker f ⊓ Setoid.ker g = ⊥ := le_bot_iff.mp fun {x y} ⟨k, l⟩ => h x y k l

/-! ### Three elements: 01|2, 0|12 and 02|1 -/

abbrev a : Setoid (Fin 3) := Setoid.ker (![0, 0, 1] : Fin 3 → ℕ)
abbrev b : Setoid (Fin 3) := Setoid.ker (![0, 1, 1] : Fin 3 → ℕ)
abbrev c : Setoid (Fin 3) := Setoid.ker (![0, 1, 0] : Fin 3 → ℕ)

theorem ab : ¬ a ≤ b := fun h => absurd (h (x := 0) (y := 1) rfl) (by decide)
theorem ba : ¬ b ≤ a := fun h => absurd (h (x := 1) (y := 2) rfl) (by decide)
theorem meet_ab : a ⊓ b = ⊥ := meet_ker (by decide)
theorem meet_ac : a ⊓ c = ⊥ := meet_ker (by decide)
theorem join_ab : a ⊔ b = ⊤ := eq_top 1 fun x => by
  fin_cases x
  · exact (le_sup_left : a ≤ a ⊔ b) (x := 0) (y := 1) rfl
  · exact (a ⊔ b).refl' 1
  · exact (le_sup_right : b ≤ a ⊔ b) (x := 2) (y := 1) rfl
theorem join_bc : b ⊔ c = ⊤ := eq_top 2 fun x => by
  fin_cases x
  · exact (le_sup_right : c ≤ b ⊔ c) (x := 0) (y := 2) rfl
  · exact (le_sup_left : b ≤ b ⊔ c) (x := 1) (y := 2) rfl
  · exact (b ⊔ c).refl' 2
theorem a_bot : a ≠ ⊥ := fun h => ab (h ▸ bot_le)
theorem b_bot : b ≠ ⊥ := fun h => ba (h ▸ bot_le)
theorem a_top : a ≠ ⊤ := fun h => ba (h ▸ le_top)
theorem b_top : b ≠ ⊤ := fun h => ab (h ▸ le_top)

/-! ### Four elements: 01|2|3 is below 01|23, and 02|13 crosses both -/

abbrev p : Setoid (Fin 4) := Setoid.ker (![0, 0, 1, 2] : Fin 4 → ℕ)
abbrev q : Setoid (Fin 4) := Setoid.ker (![0, 0, 1, 1] : Fin 4 → ℕ)
abbrev r : Setoid (Fin 4) := Setoid.ker (![0, 1, 0, 1] : Fin 4 → ℕ)

theorem pq : p ≤ q := @(by decide : ∀ {x y}, p x y → q x y)
theorem qp : ¬ q ≤ p := fun h => absurd (h (x := 2) (y := 3) rfl) (by decide)
theorem pr : ¬ p ≤ r := fun h => absurd (h (x := 0) (y := 1) rfl) (by decide)
theorem rp : ¬ r ≤ p := fun h => absurd (h (x := 0) (y := 2) rfl) (by decide)
theorem qr : ¬ q ≤ r := fun h => absurd (h (x := 0) (y := 1) rfl) (by decide)
theorem rq : ¬ r ≤ q := fun h => absurd (h (x := 0) (y := 2) rfl) (by decide)
theorem meet_qr : q ⊓ r = ⊥ := meet_ker (by decide)
theorem join_rp : r ⊔ p = ⊤ := by
  have l : r ≤ r ⊔ p := le_sup_left
  have m : p ≤ r ⊔ p := le_sup_right
  have h : (r ⊔ p) 0 1 := m (x := 0) (y := 1) rfl
  refine eq_top 1 fun x => ?_
  fin_cases x
  · exact h
  · exact (r ⊔ p).refl' 1
  · exact (r ⊔ p).trans' (l (x := 2) (y := 0) rfl) h
  · exact l (x := 3) (y := 1) rfl

/-! ### Endless: put 0 and n + 1 together, and nothing else -/

def with_zero (n : ℕ) : Setoid ℕ := Setoid.ker fun m => if m = n + 1 then 0 else m
theorem with_zero_le {i j : ℕ} (h : with_zero i ≤ with_zero j) : i = j := by
  have l : with_zero i 0 (i + 1) := by
    show (if 0 = i + 1 then 0 else 0) = if i + 1 = i + 1 then 0 else i + 1
    simp
  have k : (if 0 = j + 1 then 0 else 0) = if i + 1 = j + 1 then 0 else i + 1 := h l
  by_contra n
  simp [n] at k

end Odbas.Partitions
