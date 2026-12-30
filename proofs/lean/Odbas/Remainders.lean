import Odbas.NearMisses
import Odbas.Partial

/-! The remainder of a division. There are several, which differ for negative numbers, and none
is defined when dividing by 0. -/

namespace Odbas.Remainders
open Partial

/-- What is needed to refute things: some small remainders. -/
structure Small {S : Type} [Zero S] [One S] [OfNat S 2] (op : S → S → S → Prop) : Prop where
  distinct : (0 : S) ≠ 1 ∧ (0 : S) ≠ 2 ∧ (1 : S) ≠ 2
  no : ∀ a c, ¬ op a 0 c
  zero : ∀ b c, op 0 b c → c = 0
  self : ∀ a c, op a a c → c = 0
  zero_one : ∀ c, op 0 1 c ↔ c = 0
  zero_two : ∀ c, op 0 2 c ↔ c = 0
  one_one : ∀ c, op 1 1 c ↔ c = 0
  one_two : ∀ c, op 1 2 c ↔ c = 1
  two_one : ∀ c, op 2 1 c ↔ c = 0
  two_two : ∀ c, op 2 2 c ↔ c = 0

section
set_option linter.unusedSimpArgs false
variable {S : Type} [Zero S] [One S] [OfNat S 2] {op : S → S → S → Prop} (s : Small op)
include s

theorem not_associative : ¬ Associative op := fun h => by
  have g := h 0 1 1 0
  simp [s.no, s.zero_one, s.zero_two, s.one_one, s.one_two, s.two_one, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_flexible : ¬ Flexible op := fun h => by
  have g := h 1 1 0
  simp [s.no, s.zero_one, s.zero_two, s.one_one, s.one_two, s.two_one, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_leftZeropotent : ¬ LeftZeropotent op := fun h => by
  have g := h 1 0 0
  simp [s.no, s.zero_one, s.zero_two, s.one_one, s.one_two, s.two_one, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_leftAutodistributive : ¬ LeftAutodistributive op := fun h => by
  have g := h 0 1 2 0
  simp [s.no, s.zero_one, s.zero_two, s.one_one, s.one_two, s.two_one, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_rightAutodistributive : ¬ RightAutodistributive op := fun h => by
  have g := h 1 0 1 0
  simp [s.no, s.zero_one, s.zero_two, s.one_one, s.one_two, s.two_one, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_leftAlternative : ¬ LeftAlternative op := fun h => by
  have g := h 1 1 0
  simp [s.no, s.zero_one, s.zero_two, s.one_one, s.one_two, s.two_one, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_rightAlternative : ¬ RightAlternative op := fun h => by
  have g := h 1 0 0
  simp [s.no, s.zero_one, s.zero_two, s.one_one, s.one_two, s.two_one, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_moufang : ¬ Moufang op := fun h => by
  have g := h 1 1 1 0
  simp [s.no, s.zero_one, s.zero_two, s.one_one, s.one_two, s.two_one, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_leftSemimedial : ¬ LeftSemimedial op := fun h => by
  have g := h 1 2 2 0
  simp [s.no, s.zero_one, s.zero_two, s.one_one, s.one_two, s.two_one, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_rightSemimedial : ¬ RightSemimedial op := fun h => by
  have g := h 2 0 1 0
  simp [s.no, s.zero_one, s.zero_two, s.one_one, s.one_two, s.two_one, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_medial : ¬ Medial op := fun h => by
  have g := h 0 1 2 2 0
  simp [s.no, s.zero_one, s.zero_two, s.one_one, s.one_two, s.two_one, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_powerAssociative : ¬ PowerAssociative op := fun h => by
  have g := h 1 0 1 0
  simp [Power, s.no, s.zero_one, s.zero_two, s.one_one, s.one_two, s.two_one, s.two_two, s.distinct, s.distinct.1.symm,
    s.distinct.2.1.symm, s.distinct.2.2.symm] at g
theorem not_rightUnital : ¬ RightUnital op := fun ⟨e, h, _⟩ => by
  have e0 : e = 0 := s.self _ _ (h e)
  subst e0; exact s.no _ _ (h 0)
theorem not_rightAbsorbant : ¬ RightAbsorbant op := fun ⟨z, h⟩ => by
  have z0 : z = 0 := s.zero _ _ (h 0)
  subst z0; exact s.no _ _ (h 0)
theorem not_leftCancellative : ¬ LeftCancellative op := fun h =>
  s.distinct.2.2 (h 0 1 2 0 ((s.zero_one _).mpr rfl) ((s.zero_two _).mpr rfl))
theorem not_rightCancellative : ¬ RightCancellative op := fun h =>
  s.distinct.1 (h 1 0 1 0 ((s.zero_one _).mpr rfl) ((s.one_one _).mpr rfl))
theorem not_rightDivisible : ¬ RightDivisible op := fun h => by
  obtain ⟨y, g, _⟩ := h 0 1; exact s.distinct.1 (s.zero _ _ g).symm
theorem not_rightUnar : ¬ RightUnar op := fun h =>
  s.distinct.1 ((s.one_two _).mp ((h 2 0 1 0).mp ((s.zero_two _).mpr rfl)))
/-- Neither side is ever defined, since a mod a is 0. -/
theorem jordanIdentity : JordanIdentity op := fun a b v => by
  constructor
  · rintro ⟨x, y, _, h2, h3⟩; obtain rfl := s.self _ _ h2; exact (s.no _ _ h3).elim
  · rintro ⟨x, y, h1, h2, _⟩; obtain rfl := s.self _ _ h1; exact (s.no _ _ h2).elim

theorem unipotent : WhereDefined.Unipotent op := fun a b u v h k =>
  (s.self a u h).trans (s.self b v k).symm
theorem rightZeropotent : WhereDefined.RightZeropotent op := fun a b x v h k => by
  cases s.self a x h; exact s.zero b v k
theorem leftAbsorbant : WhereDefined.LeftAbsorbant op := ⟨0, ⟨1, 0, (s.zero_one 0).mpr rfl⟩, s.zero⟩


end
end Odbas.Remainders
