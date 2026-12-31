import Odbas.Binary

/-! Proofs for the implications of fuzzy logic, whose truth values go from `zero` to `one`. They are
different, but most of their properties only depend on what follows. -/

namespace Odbas.Implications
set_option linter.unusedSectionVars false
open Binary

structure Implication {S : Type u} (f : S → S → S) (one zero : S) : Prop where
  self : ∀ a, f a a = one
  from_true : ∀ a, f one a = a
  to_true : ∀ a, f a one = one
  from_false : ∀ a, f zero a = one
  two : one ≠ zero

variable {S : Type u} {f : S → S → S} {one zero : S} (i : Implication f one zero)
include i

theorem closed : Closed f := fun _ _ => ⟨_, rfl⟩
theorem wellDefined : WellDefined f := by rintro a b c d rfl rfl; rfl
theorem leftUnital : LeftUnital f :=
  ⟨one, i.from_true, fun e h => (h e).symm.trans (i.self e)⟩
theorem rightAbsorbant : RightAbsorbant f := ⟨one, i.to_true⟩
theorem unipotent : Unipotent f := fun a b => (i.self a).trans (i.self b).symm
theorem leftZeropotent : LeftZeropotent f := fun a b => by rw [i.self, i.to_true]
theorem jordanIdentity : JordanIdentity f := fun a b => by rw [i.self, i.to_true, i.to_true, i.to_true]
theorem weaklyInversible : WeaklyInversible f := ⟨one, .inl i.from_true, fun a => ⟨a, i.self a, i.self a⟩⟩
theorem regular : Regular f := fun a => ⟨a, by rw [i.self, i.from_true]⟩
/-- Any x will do for `zero`: both `zero` itself and `one` do. -/
theorem not_uniquelyRegular : ¬ UniquelyRegular f := fun h => i.two <| by
  obtain ⟨x, _, u⟩ := h zero
  exact (u one ⟨by rw [i.from_false, i.from_true], by rw [i.from_true, i.from_false]⟩).trans
    (u zero ⟨by rw [i.self, i.from_true], by rw [i.self, i.from_true]⟩).symm
theorem regular_not_unique (a : S) : ∃ x, f (f a x) a = a ∧ f (f x a) x = x :=
  ⟨a, by rw [i.self, i.from_true], by rw [i.self, i.from_true]⟩

theorem not_rightUnital : ¬ RightUnital f := fun ⟨e, h, _⟩ =>
  i.two ((i.from_false e).symm.trans (h zero))
theorem no_neutral (e : S) : ¬ Neutral f e := fun h => i.two ((i.from_false e).symm.trans (h zero).1)
theorem not_unital : ¬ Unital f := fun ⟨e, h, _⟩ => no_neutral i e h
theorem not_inversible : ¬ Inversible f := fun ⟨e, h, _⟩ => no_neutral i e h
theorem not_leftInversible : ¬ LeftInversible f := fun ⟨e, h, _⟩ => no_neutral i e h
theorem not_rightInversible : ¬ RightInversible f := fun ⟨e, h, _⟩ => no_neutral i e h
theorem not_centerless : ¬ Centerless f := fun ⟨e, h, _⟩ => no_neutral i e h
theorem not_anticommutative : ¬ Anticommutative f := fun ⟨e, h, _⟩ => no_neutral i e h
theorem not_leftAnticommutative : ¬ LeftAnticommutative f := fun ⟨e, h, _⟩ => no_neutral i e h
theorem not_rightAnticommutative : ¬ RightAnticommutative f := fun ⟨e, h, _⟩ => no_neutral i e h
theorem not_periodic : ¬ Periodic f := fun ⟨e, h, _⟩ => no_neutral i e h
theorem not_leftCancellative : ¬ LeftCancellative f := fun h =>
  i.two (h zero one zero ((i.from_false _).trans (i.from_false _).symm))
theorem not_rightCancellative : ¬ RightCancellative f := fun h =>
  i.two (h one one zero ((i.to_true _).trans (i.to_true _).symm))
theorem not_associative : ¬ Associative f := fun h => i.two <| by
  have := h zero zero zero; rw [i.self, i.from_true, i.to_true] at this; exact this.symm
theorem not_flexible : ¬ Flexible f := fun h => i.two <| by
  have := h zero zero; rw [i.self, i.from_true, i.to_true] at this; exact this.symm
theorem not_commutative : ¬ Commutative f := fun h => i.two <| by
  have := h zero one; rwa [i.to_true, i.from_true] at this
theorem not_leftAbsorbant : ¬ LeftAbsorbant f := fun ⟨z, h⟩ => i.two <| by
  have : one = z := (i.to_true z).symm.trans (h one)
  subst this; exact (h zero).symm.trans (i.from_true zero)
theorem not_absorbant : ¬ Absorbant f := fun ⟨z, h⟩ => not_leftAbsorbant i ⟨z, fun a => (h a).2⟩
theorem not_idempotent : ¬ Idempotent f := fun h => i.two ((i.self zero).symm.trans (h zero))
theorem not_conservative : ¬ Conservative f := fun h =>
  i.two ((i.self zero).symm.trans ((h zero zero).elim id id))
theorem not_rightZeropotent : ¬ RightZeropotent f := fun h => i.two <| by
  have := h zero zero; rw [i.self, i.from_true] at this; exact this.symm
theorem not_leftUnar : ¬ LeftUnar f := fun h => i.two <| by
  have := h one one zero; rwa [i.from_true, i.from_true] at this
theorem not_rightUnar : ¬ RightUnar f := fun h => i.two <| by
  have := h zero zero one; rwa [i.from_false, i.from_true] at this
theorem not_leftZero : ¬ LeftZero f := fun h => i.two ((i.self zero).symm.trans (h zero zero))
theorem not_rightZero : ¬ RightZero f := fun h => i.two ((i.self zero).symm.trans (h zero zero))
theorem not_rightAutodistributive : ¬ RightAutodistributive f := fun h => i.two <| by
  have := h zero zero zero; rw [i.self, i.from_true, i.self] at this; exact this.symm
theorem not_moufang : ¬ Moufang f := fun h => i.two <| by
  have := h one zero zero
  simpa only [i.from_true, i.self, i.to_true] using this
theorem not_leftAlternative : ¬ LeftAlternative f := fun h => i.two <| by
  have := h zero zero; rw [i.self, i.from_true, i.to_true] at this; exact this.symm
theorem not_rightAlternative : ¬ RightAlternative f := fun h => i.two <| by
  have := h zero zero; rw [i.self, i.from_true, i.to_true] at this; exact this.symm
theorem not_leftSemimedial : ¬ LeftSemimedial f := fun h => i.two <| by
  have := h zero one zero
  rw [i.self, i.from_true, i.from_true, i.from_false, i.from_true] at this; exact this.symm
theorem not_rightSemimedial : ¬ RightSemimedial f := fun h => i.two <| by
  have := h zero zero one
  rw [i.self, i.from_false, i.to_true, i.from_true, i.from_true] at this; exact this
theorem not_medial : ¬ Medial f := fun h => i.two <| by
  have := h zero zero one zero
  rw [i.self, i.from_true, i.from_true, i.from_false, i.from_true] at this; exact this.symm
theorem not_powerAssociative : ¬ PowerAssociative f := fun h => i.two <| by
  have : f zero (f zero zero) = f (f zero zero) zero := h zero 0 1
  rwa [i.from_false, i.self, i.from_true] at this
theorem not_central : ¬ Central f := fun h => i.two <| by
  have := h zero zero zero; rwa [i.self] at this
theorem not_leftDivisible : ¬ LeftDivisible f := fun h => i.two <| by
  obtain ⟨x, k, _⟩ := h one zero; exact (i.to_true x).symm.trans k
theorem not_rightDivisible : ¬ RightDivisible f := fun h => i.two <| by
  obtain ⟨x, k, _⟩ := h zero zero; exact (i.from_false x).symm.trans k

end Odbas.Implications
