import Odbas.Partial
import Odbas.Unary

/-! Operations that are not defined everywhere, as functions to `Option`: `f a b` is `some c`, or
`none` when it is not defined.

Then a property is an equation between two values of `Option`, which can be computed. This is what
`lift` is for: a side of an equation is `none` as soon as some part of it is. -/

namespace Odbas.Partial
variable {S : Type u} (f : S → S → Option S)

/-- `a ○ b` is defined, and is `c`. -/
abbrev results (a b c : S) : Prop := f a b = some c
abbrev lift : Option S → Option S → Option S
  | some a, some b => f a b
  | _, _ => none

private theorem lift_eq (x y : Option S) (c : S) :
    lift f x y = some c ↔ ∃ a b, x = some a ∧ y = some b ∧ f a b = some c := by
  cases x <;> cases y <;> simp [lift]

theorem associative_iff : Associative (results f) ↔ ∀ a b c : S,
    lift f (lift f (some a) (some b)) (some c) = lift f (some a) (lift f (some b) (some c)) := by
  constructor
  · exact fun h a b c => Option.ext fun v => by simpa [lift_eq] using h a b c v
  · intro h a b c v
    have := congrArg (· = some v) (h a b c); simpa [lift_eq] using this
theorem flexible_iff : Flexible (results f) ↔ ∀ a b : S,
    lift f (lift f (some a) (some b)) (some a) = lift f (some a) (lift f (some b) (some a)) := by
  constructor
  · exact fun h a b => Option.ext fun v => by simpa [lift_eq] using h a b v
  · intro h a b v
    have := congrArg (· = some v) (h a b); simpa [lift_eq] using this
theorem commutative_iff : Commutative (results f) ↔ ∀ a b : S,
    lift f (some a) (some b) = lift f (some b) (some a) := by
  constructor
  · exact fun h a b => Option.ext fun v => by simpa [lift_eq] using h a b v
  · intro h a b v
    have := congrArg (· = some v) (h a b); simpa [lift_eq] using this
theorem unipotent_iff : Unipotent (results f) ↔ ∀ a b : S,
    lift f (some a) (some a) = lift f (some b) (some b) := by
  constructor
  · exact fun h a b => Option.ext fun v => by simpa [lift_eq] using h a b v
  · intro h a b v
    have := congrArg (· = some v) (h a b); simpa [lift_eq] using this
theorem leftZeropotent_iff : LeftZeropotent (results f) ↔ ∀ a b : S,
    lift f (some b) (lift f (some a) (some a)) = lift f (some a) (some a) := by
  constructor
  · exact fun h a b => Option.ext fun v => by simpa [lift_eq] using h a b v
  · intro h a b v
    have := congrArg (· = some v) (h a b); simpa [lift_eq] using this
theorem rightZeropotent_iff : RightZeropotent (results f) ↔ ∀ a b : S,
    lift f (lift f (some a) (some a)) (some b) = lift f (some a) (some a) := by
  constructor
  · exact fun h a b => Option.ext fun v => by simpa [lift_eq] using h a b v
  · intro h a b v
    have := congrArg (· = some v) (h a b); simpa [lift_eq] using this
theorem leftUnar_iff : LeftUnar (results f) ↔ ∀ a b c : S,
    lift f (some a) (some b) = lift f (some a) (some c) := by
  constructor
  · exact fun h a b c => Option.ext fun v => by simpa [lift_eq] using h a b c v
  · intro h a b c v
    have := congrArg (· = some v) (h a b c); simpa [lift_eq] using this
theorem rightUnar_iff : RightUnar (results f) ↔ ∀ a b c : S,
    lift f (some b) (some a) = lift f (some c) (some a) := by
  constructor
  · exact fun h a b c => Option.ext fun v => by simpa [lift_eq] using h a b c v
  · intro h a b c v
    have := congrArg (· = some v) (h a b c); simpa [lift_eq] using this
theorem leftAutodistributive_iff : LeftAutodistributive (results f) ↔ ∀ a b c : S,
    lift f (some a) (lift f (some b) (some c)) = lift f (lift f (some a) (some b)) (lift f (some a) (some c)) := by
  constructor
  · exact fun h a b c => Option.ext fun v => by simpa [lift_eq] using h a b c v
  · intro h a b c v
    have := congrArg (· = some v) (h a b c); simpa [lift_eq] using this
theorem rightAutodistributive_iff : RightAutodistributive (results f) ↔ ∀ a b c : S,
    lift f (lift f (some b) (some c)) (some a) = lift f (lift f (some b) (some a)) (lift f (some c) (some a)) := by
  constructor
  · exact fun h a b c => Option.ext fun v => by simpa [lift_eq] using h a b c v
  · intro h a b c v
    have := congrArg (· = some v) (h a b c); simpa [lift_eq] using this
theorem leftAlternative_iff : LeftAlternative (results f) ↔ ∀ a b : S,
    lift f (lift f (some a) (some a)) (some b) = lift f (some a) (lift f (some a) (some b)) := by
  constructor
  · exact fun h a b => Option.ext fun v => by simpa [lift_eq] using h a b v
  · intro h a b v
    have := congrArg (· = some v) (h a b); simpa [lift_eq] using this
theorem rightAlternative_iff : RightAlternative (results f) ↔ ∀ a b : S,
    lift f (lift f (some b) (some a)) (some a) = lift f (some b) (lift f (some a) (some a)) := by
  constructor
  · exact fun h a b => Option.ext fun v => by simpa [lift_eq] using h a b v
  · intro h a b v
    have := congrArg (· = some v) (h a b); simpa [lift_eq] using this
theorem moufang_iff : Moufang (results f) ↔ ∀ a b c : S,
    lift f (some a) (lift f (some b) (lift f (some a) (some c))) = lift f (lift f (lift f (some a) (some b)) (some a)) (some c) := by
  constructor
  · exact fun h a b c => Option.ext fun v => by
      have := h a b c v; simp only [lift_eq, results, Option.some.injEq] at this ⊢; grind
  · intro h a b c v
    have := congrArg (· = some v) (h a b c)
    simp only [lift_eq, results, Option.some.injEq, eq_iff_iff] at this ⊢; grind
theorem leftSemimedial_iff : LeftSemimedial (results f) ↔ ∀ a b c : S,
    lift f (lift f (some a) (some a)) (lift f (some b) (some c)) = lift f (lift f (some a) (some b)) (lift f (some a) (some c)) := by
  constructor
  · exact fun h a b c => Option.ext fun v => by simpa [lift_eq] using h a b c v
  · intro h a b c v
    have := congrArg (· = some v) (h a b c); simpa [lift_eq] using this
theorem rightSemimedial_iff : RightSemimedial (results f) ↔ ∀ a b c : S,
    lift f (lift f (some b) (some c)) (lift f (some a) (some a)) = lift f (lift f (some b) (some a)) (lift f (some c) (some a)) := by
  constructor
  · exact fun h a b c => Option.ext fun v => by simpa [lift_eq] using h a b c v
  · intro h a b c v
    have := congrArg (· = some v) (h a b c); simpa [lift_eq] using this
theorem medial_iff : Medial (results f) ↔ ∀ a b c d : S,
    lift f (lift f (some a) (some b)) (lift f (some c) (some d)) = lift f (lift f (some a) (some c)) (lift f (some b) (some d)) := by
  constructor
  · exact fun h a b c d => Option.ext fun v => by simpa [lift_eq] using h a b c d v
  · intro h a b c d v
    have := congrArg (· = some v) (h a b c d); simpa [lift_eq] using this
theorem jordanIdentity_iff : JordanIdentity (results f) ↔ ∀ a b : S,
    lift f (lift f (some a) (some b)) (lift f (some a) (some a)) = lift f (some a) (lift f (some b) (lift f (some a) (some a))) := by
  constructor
  · exact fun h a b => Option.ext fun v => by
      have := h a b v; simp only [lift_eq, results, Option.some.injEq] at this ⊢; grind
  · intro h a b v
    have := congrArg (· = some v) (h a b)
    simp only [lift_eq, results, Option.some.injEq, eq_iff_iff] at this ⊢; grind
theorem central_iff : Central (results f) ↔ ∀ a b c : S,
    lift f (lift f (some a) (some b)) (lift f (some b) (some c)) = (some b) := by
  simp [Central, lift_eq]

/-- With `none` as an element among the others, `lift f` is defined everywhere. -/
theorem lift_none (x : Option S) : lift f x none = none := by cases x <;> rfl
theorem lift_associative (h : Associative (results f)) : Binary.Associative (lift f) := by
  rintro (_ | a) (_ | b) (_ | c) <;> first | exact (associative_iff f).mp h _ _ _ | simp [lift]
theorem lift_commutative (h : Commutative (results f)) : Binary.Commutative (lift f) := by
  rintro (_ | a) (_ | b) <;> first | exact (commutative_iff f).mp h _ _ | rfl

theorem power_lift (a : S) (n : Nat) (x : S) :
    Power (results f) a n x ↔ Binary.power (lift f) (some a) n = some x := by
  induction n generalizing x with
  | zero => exact ⟨fun h => congrArg some h.symm, fun h => (Option.some.inj h).symm⟩
  | succ n ih => simp only [Power, ih]; rw [show Binary.power (lift f) (some a) (n + 1) = lift f (Binary.power (lift f) (some a) n) (some a) from rfl, lift_eq]; simp
theorem powerAssociative_iff : PowerAssociative (results f) ↔ ∀ (a : S) (m n : Nat),
    lift f (Binary.power (lift f) (some a) m) (Binary.power (lift f) (some a) n) =
      Binary.power (lift f) (some a) (m + n + 1) := by
  constructor
  · exact fun h a m n => Option.ext fun v => by
      simpa only [lift_eq, power_lift, exists_and_left] using h a m n v
  · intro h a m n v
    have := congrArg (· = some v) (h a m n)
    simpa only [lift_eq, power_lift, exists_and_left, eq_iff_iff] using this

theorem wellDefined : WellDefined (results f) := by
  rintro a b _ _ x y rfl rfl h g; exact Option.some.inj (h.symm.trans g)

/-! ### What follows from other properties

The rules of `data/rules.toml` are about operations that are defined everywhere, which `lift f` is. -/

section
variable {f} (A : Associative (results f))
include A

theorem powerAssociative_of : PowerAssociative (results f) :=
  (powerAssociative_iff f).mpr fun a m n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (lift_associative f A _ _ _).symm.trans (congrArg (lift f · (some a)) ih)
theorem leftAlternative_of : LeftAlternative (results f) :=
  (leftAlternative_iff f).mpr fun _ _ => lift_associative f A _ _ _
theorem rightAlternative_of : RightAlternative (results f) :=
  (rightAlternative_iff f).mpr fun _ _ => lift_associative f A _ _ _
theorem flexible_of : Flexible (results f) :=
  (flexible_iff f).mpr fun _ _ => lift_associative f A _ _ _
theorem moufang_of : Moufang (results f) := (moufang_iff f).mpr fun a b c => by
  rw [lift_associative f A, lift_associative f A]
theorem jordanIdentity_of : JordanIdentity (results f) := (jordanIdentity_iff f).mpr fun _ _ =>
  lift_associative f A _ _ _

variable (C : Commutative (results f))
include C

theorem medial_of : Medial (results f) := (medial_iff f).mpr fun a b c d => by
  have : Std.Associative (lift f) := ⟨lift_associative f A⟩
  have : Std.Commutative (lift f) := ⟨lift_commutative f C⟩
  ac_rfl
theorem leftSemimedial_of : LeftSemimedial (results f) := fun a b c => medial_of A C a a b c
theorem rightSemimedial_of : RightSemimedial (results f) := fun a b c => medial_of A C b c a a

variable (I : Idempotent (results f))
include I

theorem leftAutodistributive_of : LeftAutodistributive (results f) :=
  (leftAutodistributive_iff f).mpr fun a b c => by
    have h := (medial_iff f).mp (medial_of A C) a a b c
    rwa [show lift f (some a) (some a) = some a from I a] at h
theorem rightAutodistributive_of : RightAutodistributive (results f) :=
  (rightAutodistributive_iff f).mpr fun a b c => by
    have h := (medial_iff f).mp (medial_of A C) b c a a
    rwa [show lift f (some a) (some a) = some a from I a] at h

end

theorem flexible_of_commutative {f : S → S → Option S} (C : Commutative (results f)) :
    Flexible (results f) := (flexible_iff f).mpr fun a b => by
  rw [lift_commutative f C (some b), lift_commutative f C]

end Odbas.Partial
