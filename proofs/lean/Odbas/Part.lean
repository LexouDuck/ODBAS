import Odbas.Partial

/-! What fails on a part of a set, such as ℕ among the real numbers, fails on the whole set.

`f` is an operation on the part `T`, and `ι` says which element of `S` each element of `T` is. -/

namespace Odbas.Part
variable {S : Type u} {T : Type v} {f : T → T → T} {ι : T → S}

/-! ### When the operation is defined everywhere -/

/-- On the part, `op` is `f`. -/
structure Of (op : S → S → S) (f : T → T → T) (ι : T → S) : Prop where
  injective {a b : T} : ι a = ι b → a = b
  same (a b : T) : op (ι a) (ι b) = ι (f a b)

section
variable {op : S → S → S} (p : Of op f ι)
include p

theorem Of.eq {a b : T} : ι a = ι b ↔ a = b := ⟨p.injective, fun h => h ▸ rfl⟩
theorem power (a : T) (n : Nat) : Binary.power op (ι a) n = ι (Binary.power f a n) := by
  induction n with
  | zero => rfl
  | succ n ih => show op (Binary.power op (ι a) n) (ι a) = _; rw [ih, p.same]
theorem leftCancellative : ¬ Binary.LeftCancellative f → ¬ Binary.LeftCancellative op := mt fun h a b c e =>
  p.injective (h (ι a) (ι b) (ι c) (by rw [p.same, p.same, e]))
theorem rightCancellative : ¬ Binary.RightCancellative f → ¬ Binary.RightCancellative op := mt fun h a b c e =>
  p.injective (h (ι a) (ι b) (ι c) (by rw [p.same, p.same, e]))
theorem associative : ¬ Binary.Associative f → ¬ Binary.Associative op := mt fun h a b c => by
  simpa only [p.same, p.eq] using h (ι a) (ι b) (ι c)
theorem flexible : ¬ Binary.Flexible f → ¬ Binary.Flexible op := mt fun h a b => by
  simpa only [p.same, p.eq] using h (ι a) (ι b)
theorem commutative : ¬ Binary.Commutative f → ¬ Binary.Commutative op := mt fun h a b => by
  simpa only [p.same, p.eq] using h (ι a) (ι b)
theorem idempotent : ¬ Binary.Idempotent f → ¬ Binary.Idempotent op := mt fun h a => by
  simpa only [p.same, p.eq] using h (ι a)
theorem conservative : ¬ Binary.Conservative f → ¬ Binary.Conservative op := mt fun h a b => by
  simpa only [p.same, p.eq] using h (ι a) (ι b)
theorem unipotent : ¬ Binary.Unipotent f → ¬ Binary.Unipotent op := mt fun h a b => by
  simpa only [p.same, p.eq] using h (ι a) (ι b)
theorem leftZeropotent : ¬ Binary.LeftZeropotent f → ¬ Binary.LeftZeropotent op := mt fun h a b => by
  simpa only [p.same, p.eq] using h (ι a) (ι b)
theorem rightZeropotent : ¬ Binary.RightZeropotent f → ¬ Binary.RightZeropotent op := mt fun h a b => by
  simpa only [p.same, p.eq] using h (ι a) (ι b)
theorem leftUnar : ¬ Binary.LeftUnar f → ¬ Binary.LeftUnar op := mt fun h a b c => by
  simpa only [p.same, p.eq] using h (ι a) (ι b) (ι c)
theorem rightUnar : ¬ Binary.RightUnar f → ¬ Binary.RightUnar op := mt fun h a b c => by
  simpa only [p.same, p.eq] using h (ι a) (ι b) (ι c)
theorem leftZero : ¬ Binary.LeftZero f → ¬ Binary.LeftZero op := mt fun h a b => by
  simpa only [p.same, p.eq] using h (ι a) (ι b)
theorem rightZero : ¬ Binary.RightZero f → ¬ Binary.RightZero op := mt fun h a b => by
  simpa only [p.same, p.eq] using h (ι a) (ι b)
theorem leftAutodistributive : ¬ Binary.LeftAutodistributive f → ¬ Binary.LeftAutodistributive op := mt fun h a b c => by
  simpa only [p.same, p.eq] using h (ι a) (ι b) (ι c)
theorem rightAutodistributive : ¬ Binary.RightAutodistributive f → ¬ Binary.RightAutodistributive op := mt fun h a b c => by
  simpa only [p.same, p.eq] using h (ι a) (ι b) (ι c)
theorem leftAlternative : ¬ Binary.LeftAlternative f → ¬ Binary.LeftAlternative op := mt fun h a b => by
  simpa only [p.same, p.eq] using h (ι a) (ι b)
theorem rightAlternative : ¬ Binary.RightAlternative f → ¬ Binary.RightAlternative op := mt fun h a b => by
  simpa only [p.same, p.eq] using h (ι a) (ι b)
theorem moufang : ¬ Binary.Moufang f → ¬ Binary.Moufang op := mt fun h a b c => by
  simpa only [p.same, p.eq] using h (ι a) (ι b) (ι c)
theorem leftSemimedial : ¬ Binary.LeftSemimedial f → ¬ Binary.LeftSemimedial op := mt fun h a b c => by
  simpa only [p.same, p.eq] using h (ι a) (ι b) (ι c)
theorem rightSemimedial : ¬ Binary.RightSemimedial f → ¬ Binary.RightSemimedial op := mt fun h a b c => by
  simpa only [p.same, p.eq] using h (ι a) (ι b) (ι c)
theorem medial : ¬ Binary.Medial f → ¬ Binary.Medial op := mt fun h a b c d => by
  simpa only [p.same, p.eq] using h (ι a) (ι b) (ι c) (ι d)
theorem jordanIdentity : ¬ Binary.JordanIdentity f → ¬ Binary.JordanIdentity op := mt fun h a b => by
  simpa only [p.same, p.eq] using h (ι a) (ι b)
theorem central : ¬ Binary.Central f → ¬ Binary.Central op := mt fun h a b c => by
  simpa only [p.same, p.eq] using h (ι a) (ι b) (ι c)
theorem powerAssociative : ¬ Binary.PowerAssociative f → ¬ Binary.PowerAssociative op :=
  mt fun h a m n => p.injective (by
    rw [← p.same, ← power p, ← power p, ← power p]; exact h (ι a) m n)
end

/-! ### When it is not -/

/-- On the part, `op` is defined, and is `f`. -/
structure Among (op : S → S → S → Prop) (f : T → T → T) (ι : T → S) : Prop where
  injective {a b : T} : ι a = ι b → a = b
  same (a b : T) (c : S) : op (ι a) (ι b) c ↔ c = ι (f a b)

section
variable {op : S → S → S → Prop} (p : Among op f ι)
include p

theorem Among.eq {a b : T} : ι a = ι b ↔ a = b := ⟨p.injective, fun h => h ▸ rfl⟩
theorem Among.all {a b : T} : (∀ v, v = ι a ↔ v = ι b) ↔ a = b :=
  ⟨fun h => p.injective ((h _).mp rfl), fun h _ => h ▸ Iff.rfl⟩
theorem powers (a : T) (n : Nat) (x : S) : Partial.Power op (ι a) n x ↔ x = ι (Binary.power f a n) := by
  induction n generalizing x with
  | zero => exact Iff.rfl
  | succ n ih => simp only [Partial.Power, ih, exists_eq_left, p.same]
theorem leftCancellative_among : ¬ Binary.LeftCancellative f → ¬ Partial.LeftCancellative op := mt fun h a b c e =>
  p.injective (h (ι a) (ι b) (ι c) _ ((p.same _ _ _).mpr rfl) ((p.same _ _ _).mpr (e ▸ rfl)))
theorem rightCancellative_among : ¬ Binary.RightCancellative f → ¬ Partial.RightCancellative op := mt fun h a b c e =>
  p.injective (h (ι a) (ι b) (ι c) _ ((p.same _ _ _).mpr rfl) ((p.same _ _ _).mpr (e ▸ rfl)))
theorem associative_among : ¬ Binary.Associative f → ¬ Partial.Associative op := mt fun h a b c => p.all.mp fun v => by
  simpa only [p.same, exists_and_left, exists_eq_left] using h (ι a) (ι b) (ι c) v
theorem flexible_among : ¬ Binary.Flexible f → ¬ Partial.Flexible op := mt fun h a b => p.all.mp fun v => by
  simpa only [p.same, exists_and_left, exists_eq_left] using h (ι a) (ι b) v
theorem commutative_among : ¬ Binary.Commutative f → ¬ Partial.Commutative op := mt fun h a b => p.all.mp fun v => by
  simpa only [p.same, exists_and_left, exists_eq_left] using h (ι a) (ι b) v
theorem idempotent_among : ¬ Binary.Idempotent f → ¬ Partial.Idempotent op := mt fun h a => by
  simpa only [p.same, p.eq, eq_comm] using h (ι a)
theorem conservative_among : ¬ Binary.Conservative f → ¬ Partial.Conservative op := mt fun h a b => by
  simpa only [p.same, p.eq, eq_comm] using h (ι a) (ι b)
theorem unipotent_among : ¬ Binary.Unipotent f → ¬ Partial.Unipotent op := mt fun h a b => p.all.mp fun v => by
  simpa only [p.same, exists_and_left, exists_eq_left] using h (ι a) (ι b) v
theorem leftZeropotent_among : ¬ Binary.LeftZeropotent f → ¬ Partial.LeftZeropotent op := mt fun h a b => p.all.mp fun v => by
  simpa only [p.same, exists_and_left, exists_eq_left] using h (ι a) (ι b) v
theorem rightZeropotent_among : ¬ Binary.RightZeropotent f → ¬ Partial.RightZeropotent op := mt fun h a b => p.all.mp fun v => by
  simpa only [p.same, exists_and_left, exists_eq_left] using h (ι a) (ι b) v
theorem leftUnar_among : ¬ Binary.LeftUnar f → ¬ Partial.LeftUnar op := mt fun h a b c => p.all.mp fun v => by
  simpa only [p.same, exists_and_left, exists_eq_left] using h (ι a) (ι b) (ι c) v
theorem rightUnar_among : ¬ Binary.RightUnar f → ¬ Partial.RightUnar op := mt fun h a b c => p.all.mp fun v => by
  simpa only [p.same, exists_and_left, exists_eq_left] using h (ι a) (ι b) (ι c) v
theorem leftZero_among : ¬ Binary.LeftZero f → ¬ Partial.LeftZero op := mt fun h a b => by
  simpa only [p.same, p.eq, eq_comm] using h (ι a) (ι b)
theorem rightZero_among : ¬ Binary.RightZero f → ¬ Partial.RightZero op := mt fun h a b => by
  simpa only [p.same, p.eq, eq_comm] using h (ι a) (ι b)
theorem leftAutodistributive_among : ¬ Binary.LeftAutodistributive f → ¬ Partial.LeftAutodistributive op := mt fun h a b c => p.all.mp fun v => by
  simpa only [p.same, exists_and_left, exists_eq_left] using h (ι a) (ι b) (ι c) v
theorem rightAutodistributive_among : ¬ Binary.RightAutodistributive f → ¬ Partial.RightAutodistributive op := mt fun h a b c => p.all.mp fun v => by
  simpa only [p.same, exists_and_left, exists_eq_left] using h (ι a) (ι b) (ι c) v
theorem leftAlternative_among : ¬ Binary.LeftAlternative f → ¬ Partial.LeftAlternative op := mt fun h a b => p.all.mp fun v => by
  simpa only [p.same, exists_and_left, exists_eq_left] using h (ι a) (ι b) v
theorem rightAlternative_among : ¬ Binary.RightAlternative f → ¬ Partial.RightAlternative op := mt fun h a b => p.all.mp fun v => by
  simpa only [p.same, exists_and_left, exists_eq_left] using h (ι a) (ι b) v
theorem moufang_among : ¬ Binary.Moufang f → ¬ Partial.Moufang op := mt fun h a b c => p.all.mp fun v => by
  simpa only [p.same, exists_and_left, exists_eq_left] using h (ι a) (ι b) (ι c) v
theorem leftSemimedial_among : ¬ Binary.LeftSemimedial f → ¬ Partial.LeftSemimedial op := mt fun h a b c => p.all.mp fun v => by
  simpa only [p.same, exists_and_left, exists_eq_left] using h (ι a) (ι b) (ι c) v
theorem rightSemimedial_among : ¬ Binary.RightSemimedial f → ¬ Partial.RightSemimedial op := mt fun h a b c => p.all.mp fun v => by
  simpa only [p.same, exists_and_left, exists_eq_left] using h (ι a) (ι b) (ι c) v
theorem medial_among : ¬ Binary.Medial f → ¬ Partial.Medial op := mt fun h a b c d => p.all.mp fun v => by
  simpa only [p.same, exists_and_left, exists_eq_left] using h (ι a) (ι b) (ι c) (ι d) v
theorem jordanIdentity_among : ¬ Binary.JordanIdentity f → ¬ Partial.JordanIdentity op := mt fun h a b => p.all.mp fun v => by
  simpa only [p.same, exists_and_left, exists_eq_left] using h (ι a) (ι b) v
theorem central_among : ¬ Binary.Central f → ¬ Partial.Central op := mt fun h a b c => by
  simpa only [p.same, p.eq, exists_and_left, exists_eq_left, eq_comm] using h (ι a) (ι b) (ι c)
theorem powerAssociative_among : ¬ Binary.PowerAssociative f → ¬ Partial.PowerAssociative op :=
  mt fun h a m n => p.all.mp fun v => by
    simpa only [powers p, p.same, exists_and_left, exists_eq_left] using h (ι a) m n v
end
end Odbas.Part
