import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.NormNum
import Odbas.Finite
import Odbas.Generic
import Odbas.Radicable
import Odbas.Towers

/-! (𝔽_q, +) -/

namespace binary.fq.add
open Odbas
variable (F : Type) [Field F] [Finite F]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· + ·) : F → F → F) := Generic.add_closed

theorem unital : Binary.Unital ((· + ·) : F → F → F) := Generic.add_unital

theorem inversible : Binary.Inversible ((· + ·) : F → F → F) := Generic.add_inversible

theorem left_cancellative : Binary.LeftCancellative ((· + ·) : F → F → F) :=
  Generic.add_left_cancellative

theorem associative : Binary.Associative ((· + ·) : F → F → F) := Generic.add_associative

theorem commutative : Binary.Commutative ((· + ·) : F → F → F) := Generic.add_commutative

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· + ·) : F → F → F) :=
  Generic.add_not_leftAbsorbant one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : F → F → F) :=
  Generic.add_not_idempotent one_ne_zero

theorem unipotent : ¬ ∀ (F : Type) [Field F] [Finite F], Binary.Unipotent ((· + ·) : F → F → F) :=
  fun h => absurd (@h (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) inferInstance) (by decide)

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· + ·) : F → F → F) :=
  Generic.add_not_leftZeropotent one_ne_zero

theorem well_defined : Binary.WellDefined ((· + ·) : F → F → F) := Generic.add_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : F → F → F) :=
  Generic.add_not_leftUnar one_ne_zero

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· + ·) : F → F → F) :=
  Generic.add_not_leftAutodistributive one_ne_zero

theorem periodic : Binary.Periodic ((· + ·) : F → F → F) := Finite.add_periodic

theorem simple : ¬ ∀ (F : Type) [Field F] [Finite F], Binary.Simple ((· + ·) : F → F → F) :=
  fun h => by
  -- {0, 1} in the field with 4 elements
  have two : (1 : GaloisField 2 2) + 1 = 0 := by rw [one_add_one_eq_two]; exact CharTwo.two_eq_zero
  have card : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 two_ne_zero
  have : ∃ b : GaloisField 2 2, ¬ (b = 0 ∨ b = 1) := by
    by_contra n; push Not at n
    have : Function.Surjective (fun b : Bool => if b then (1 : GaloisField 2 2) else 0) := fun x =>
      (n x).elim (fun k => ⟨false, by simp [k]⟩) fun k => ⟨true, by simp [k]⟩
    have := Nat.card_le_card_of_surjective _ this
    rw [card, Nat.card_eq_fintype_card, Fintype.card_bool] at this; omega
  obtain ⟨b, hb⟩ := this
  refine Towers.not_simple_of (e := (0 : GaloisField 2 2)) (a := 1) (b := b) (N := fun x => x = 0 ∨ x = 1) (fun a => ⟨add_zero a, zero_add a⟩)
    ⟨.inl rfl, ?_, ?_, ?_⟩ (.inr rfl) one_ne_zero hb (h (GaloisField 2 2))
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp [two]
  · rintro a b e (rfl | rfl)
    · left; simpa using e
    · right; exact add_left_cancel (e.trans two.symm)
  · intro a b n e k
    rwa [show a + n + b = n by rw [add_right_comm, show a + b = 0 from e, zero_add]]

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem radicable : ¬ ∀ (F : Type) [Field F] [Finite F], Binary.Radicable ((· + ·) : F → F → F) :=
  fun h => absurd (h (ZMod 3) 1 2) (by decide)

end binary.fq.add
