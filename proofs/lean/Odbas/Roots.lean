import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.NearMisses
import Odbas.Partial

/-! `a √ b`, the b-th root of a: the number whose b-th power is a. -/

namespace Odbas.Roots
open Partial

/-- What is needed to refute things: some roots of 0, 1, 2 and 4. -/
structure Small {S : Type} [Zero S] [One S] [OfNat S 2] [OfNat S 4]
    (op : S → S → S → Prop) : Prop where
  distinct : (0 : S) ≠ 1 ∧ (0 : S) ≠ 2 ∧ (1 : S) ≠ 2
  no : ∀ a c, ¬ op a 0 c
  first : ∀ a c, op a 1 c ↔ c = a
  zero : ∀ b c, op 0 b c → c = 0
  one : ∀ b c, op 1 b c → c = 1
  zero_two : ∀ c, op 0 2 c ↔ c = 0
  one_two : ∀ c, op 1 2 c ↔ c = 1
  two_two : ∀ c, ¬ op 2 2 c
  four_two : ∀ c, op 4 2 c ↔ c = 2
  four_four : ∀ c, ¬ op 4 4 c

section
set_option linter.unusedSimpArgs false
variable {S : Type} [Zero S] [One S] [OfNat S 2] [OfNat S 4] {op : S → S → S → Prop} (s : Small op)
include s

theorem not_leftAlternative : ¬ LeftAlternative op := fun h => by
  obtain ⟨x, g, _⟩ := (h 4 2 2).mpr ⟨2, (s.four_two _).mpr rfl, (s.four_two _).mpr rfl⟩
  exact s.four_four _ g
theorem not_associative : ¬ Associative op := fun h => by
  have g := h 0 2 2 0
  simp [s.no, s.first, s.zero_two, s.one_two, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_flexible : ¬ Flexible op := fun h => by
  have g := h 2 1 2
  simp [s.no, s.first, s.zero_two, s.one_two, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_leftZeropotent : ¬ LeftZeropotent op := fun h => by
  have g := h 1 0 0
  simp [s.no, s.first, s.zero_two, s.one_two, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_leftAutodistributive : ¬ LeftAutodistributive op := fun h => by
  have g := h 0 1 1 0
  simp [s.no, s.first, s.zero_two, s.one_two, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_rightAutodistributive : ¬ RightAutodistributive op := fun h => by
  have g := h 2 0 2 0
  simp [s.no, s.first, s.zero_two, s.one_two, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_rightAlternative : ¬ RightAlternative op := fun h => by
  have g := h 2 0 0
  simp [s.no, s.first, s.zero_two, s.one_two, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_moufang : ¬ Moufang op := fun h => by
  have g := h 2 1 1 2
  simp [s.no, s.first, s.zero_two, s.one_two, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_leftSemimedial : ¬ LeftSemimedial op := fun h => by
  have g := h 1 2 2 1
  simp [s.no, s.first, s.zero_two, s.one_two, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_rightSemimedial : ¬ RightSemimedial op := fun h => by
  have g := h 2 0 1 0
  simp [s.no, s.first, s.zero_two, s.one_two, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_medial : ¬ Medial op := fun h => by
  have g := h 0 1 2 2 0
  simp [s.no, s.first, s.zero_two, s.one_two, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_leftCancellative : ¬ LeftCancellative op := fun h =>
  s.distinct.2.2 (h 1 1 2 1 ((s.first _ _).mpr rfl) ((s.one_two _).mpr rfl))
theorem not_rightAbsorbant : ¬ RightAbsorbant op := fun ⟨z, h⟩ =>
  s.distinct.1 ((s.zero _ _ (h 0)).symm.trans (s.one _ _ (h 1)))
theorem not_rightDivisible : ¬ RightDivisible op := fun h => by
  obtain ⟨y, g, _⟩ := h 0 1; exact s.distinct.1 (s.zero _ _ g).symm
theorem not_rightUnar : ¬ RightUnar op := fun h =>
  s.distinct.1 ((s.first _ _).mp ((h 1 0 1 0).mp ((s.first _ _).mpr rfl)))

end

section
variable {S : Type} [One S] {op : S → S → S → Prop} (first : ∀ a c, op a 1 c ↔ c = a)
  (self : ∀ a c, op a a c → a = 1)
include first self

theorem jordanIdentity : JordanIdentity op := fun a b v => by
  -- both sides need a √ a, so a is 1
  constructor
  · rintro ⟨x, y, h1, h2, h3⟩
    obtain rfl := self _ _ h2
    obtain rfl := (first _ _).mp h2
    obtain rfl := (first _ _).mp h3
    exact ⟨1, b, h2, (first _ _).mpr rfl, h1⟩
  · rintro ⟨x, y, h1, h2, h3⟩
    obtain rfl := self _ _ h1
    obtain rfl := (first _ _).mp h1
    obtain rfl := (first _ _).mp h2
    exact ⟨v, 1, h3, h1, (first _ _).mpr rfl⟩
theorem powerAssociative : PowerAssociative op := fun a m n v => by
  have one : ∀ k x, Power op a (k + 1) x → a = 1 := fun k => by
    induction k with
    | zero => rintro x ⟨y, rfl, h⟩; exact self _ _ h
    | succ k ih => rintro x ⟨y, h, _⟩; exact ih y h
  have all : a = 1 → ∀ k x, Power op a k x ↔ x = 1 := fun e k => by
    subst e
    induction k with
    | zero => exact fun _ => Iff.rfl
    | succ k ih =>
      intro x
      constructor
      · rintro ⟨y, h, g⟩; obtain rfl := (ih y).mp h; exact (first _ _).mp g
      · rintro rfl; exact ⟨1, (ih 1).mpr rfl, (first _ _).mpr rfl⟩
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    have e : a = 1 := by
      cases m with
      | succ m => exact one m x hx
      | zero =>
        cases n with
        | succ n => exact one n y hy
        | zero => obtain rfl := hx; obtain rfl := hy; exact self _ _ h
    rw [(all e m x).mp hx, (all e n y).mp hy] at h
    exact (all e _ v).mpr ((first _ _).mp h)
  · intro h
    have e := one _ _ h
    exact ⟨1, 1, (all e _ _).mpr rfl, (all e _ _).mpr rfl, (first _ _).mpr ((all e _ _).mp h)⟩

end

section
variable {S : Type} [Zero S] [One S] [OfNat S 2] [OfNat S 4] {op : S → S → S → Prop} (s : Small op)
  (self : ∀ a c, op a a c → a = 1)
include s self
/-- Only 1 is its own root, or has a root of its own order. -/
theorem idempotent : WhereDefined.Idempotent op := fun a v h => by
  cases self a v h; exact s.one 1 v h
theorem unipotent : WhereDefined.Unipotent op := fun a b u v h k => by
  cases self a u h; cases self b v k; exact (s.one 1 u h).trans (s.one 1 v k).symm
theorem rightZeropotent : WhereDefined.RightZeropotent op := fun a b x v h k => by
  cases self a x h; cases s.one 1 x h; exact s.one b v k
end
theorem leftAbsorbant {S : Type} [Zero S] [One S] [OfNat S 2] [OfNat S 4] {op : S → S → S → Prop}
    (s : Small op) : WhereDefined.LeftAbsorbant op :=
  ⟨1, ⟨2, 1, (s.one_two 1).mpr rfl⟩, s.one⟩

end Odbas.Roots
