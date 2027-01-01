import Odbas.Binary

/-! Proofs for the operations that have both a neutral element `e` and an absorbing one, `z`: many of
those on the interval [0;1], where one of the two is 0 and the other is 1. -/

namespace Odbas.Absorbing
set_option linter.unusedSectionVars false
open Binary

structure Monoid {S : Type u} (f : S → S → S) (e z : S) : Prop where
  associative : Associative f
  commutative : Commutative f
  neutral : Neutral f e
  takes : ∀ a, f z a = z

variable {S : Type u} {f : S → S → S} {e z : S} (m : Monoid f e z)
include m

theorem closed : Closed f := fun _ _ => ⟨_, rfl⟩
theorem wellDefined : WellDefined f := by rintro a b c d rfl rfl; rfl
theorem associative : Associative f := m.associative
theorem commutative : Commutative f := m.commutative
theorem flexible : Flexible f := fun _ _ => m.associative _ _ _
theorem leftAlternative : LeftAlternative f := fun _ _ => m.associative _ _ _
theorem rightAlternative : RightAlternative f := fun _ _ => m.associative _ _ _
theorem jordanIdentity : JordanIdentity f := fun _ _ => m.associative _ _ _
theorem moufang : Moufang f := fun _ _ _ => by rw [m.associative, m.associative]
theorem medial : Medial f := fun a c d g => by
  rw [m.associative, m.associative, ← m.associative c, m.commutative c d, m.associative d]
theorem leftSemimedial : LeftSemimedial f := fun a c d => medial m a a c d
theorem rightSemimedial : RightSemimedial f := fun a c d => medial m c d a a
theorem only {g : S} (h : Neutral f g) : g = e := (m.neutral g).2.symm.trans (h e).1
theorem unital : Unital f := ⟨e, m.neutral, fun _ => only m⟩
theorem leftUnital : LeftUnital f :=
  ⟨e, fun a => (m.neutral a).2, fun g h => (m.neutral g).1.symm.trans (h e)⟩
theorem rightUnital : RightUnital f :=
  ⟨e, fun a => (m.neutral a).1, fun g h => (m.neutral g).2.symm.trans (h e)⟩
theorem taken (a : S) : f a z = z := (m.commutative a z).trans (m.takes a)
theorem absorbant : Absorbant f := ⟨z, fun a => ⟨taken m a, m.takes a⟩⟩
theorem leftAbsorbant : LeftAbsorbant f := ⟨z, m.takes⟩
theorem rightAbsorbant : RightAbsorbant f := ⟨z, taken m⟩

/-! What fails as soon as there are two elements. -/
section
variable (h : z ≠ e)
include h

theorem not_weaklyInversible : ¬ WeaklyInversible f := fun ⟨g, n, i⟩ => h <| by
  have g : g = e := n.elim (fun n => (m.neutral g).1.symm.trans (n e))
    fun n => (m.neutral g).2.symm.trans (n e)
  subst g; obtain ⟨x, k, _⟩ := i z; exact (m.takes x).symm.trans k
theorem not_inversible : ¬ Inversible f := fun ⟨g, n, i⟩ =>
  not_weaklyInversible m h ⟨g, .inl fun a => (n a).2, i⟩
theorem not_leftInversible : ¬ LeftInversible f := fun ⟨g, n, i⟩ => h <| by
  obtain rfl := only m n; obtain ⟨x, k⟩ := i z; exact (taken m x).symm.trans k
theorem not_rightInversible : ¬ RightInversible f := fun ⟨g, n, i⟩ => h <| by
  obtain rfl := only m n; obtain ⟨x, k⟩ := i z; exact (m.takes x).symm.trans k
theorem not_leftCancellative : ¬ LeftCancellative f := fun k =>
  h (k z z e ((m.takes z).trans (m.takes e).symm))
theorem not_rightCancellative : ¬ RightCancellative f := fun k =>
  h (k z z e ((m.takes z).trans (taken m e).symm))
theorem not_centerless : ¬ Centerless f := Binary.not_centerless m.neutral (m.commutative z) h
theorem not_anticommutative : ¬ Anticommutative f := fun ⟨g, n, k⟩ => h <| by
  obtain rfl := only m n; have := k z z; rwa [m.takes, m.takes] at this
theorem not_leftAnticommutative : ¬ LeftAnticommutative f := fun ⟨g, n, k⟩ => h <| by
  obtain rfl := only m n; obtain ⟨c, ⟨i, _⟩, _⟩ := k z; exact (m.takes c).symm.trans i
theorem not_rightAnticommutative : ¬ RightAnticommutative f := fun ⟨g, n, k⟩ => h <| by
  obtain rfl := only m n; obtain ⟨c, ⟨i, _⟩, _⟩ := k z; exact (m.takes c).symm.trans i
theorem not_unipotent : ¬ Unipotent f := fun k =>
  h ((m.takes z).symm.trans ((k z e).trans (m.neutral e).1))
theorem not_periodic : ¬ Periodic f := fun ⟨g, n, k⟩ => h <| by
  obtain rfl := only m n
  obtain ⟨n, i⟩ := k z
  have : ∀ n, power f z n = z := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg (f · z) ih).trans (m.takes z)
  exact (this n).symm.trans i
theorem not_leftZeropotent : ¬ LeftZeropotent f := fun k => h <| by
  have := k e z; rwa [(m.neutral e).1, m.takes] at this
theorem not_rightZeropotent : ¬ RightZeropotent f := fun k => h <| by
  have := k e z; rwa [(m.neutral e).1, taken m] at this
theorem not_leftUnar : ¬ LeftUnar f := fun k =>
  h ((m.neutral z).2.symm.trans ((k e z e).trans (m.neutral e).1))
theorem not_rightUnar : ¬ RightUnar f := fun k =>
  h ((m.neutral z).1.symm.trans ((k e z e).trans (m.neutral e).1))
theorem not_leftZero : ¬ LeftZero f := fun k => h ((taken m e).symm.trans (k e z))
theorem not_rightZero : ¬ RightZero f := fun k => h ((m.takes e).symm.trans (k z e))
theorem not_central : ¬ Central f := fun k => h <| by
  have := k z e e; rwa [m.takes, m.takes] at this
theorem not_leftDivisible : ¬ LeftDivisible f := fun k => h <| by
  obtain ⟨x, i, _⟩ := k z e; exact (taken m x).symm.trans i
theorem not_rightDivisible : ¬ RightDivisible f := fun k => h <| by
  obtain ⟨x, i, _⟩ := k z e; exact (m.takes x).symm.trans i
end

/-! What fails if some element is not its own square. -/
section
variable {a : S} (h : f a a ≠ a)
include h

theorem not_idempotent : ¬ Idempotent f := fun k => h (k a)
theorem not_conservative : ¬ Conservative f := fun k => h ((k a a).elim id id)
theorem not_leftAutodistributive : ¬ LeftAutodistributive f := fun k => h <| by
  have := k a e e; rw [(m.neutral e).1, (m.neutral a).1] at this; exact this.symm
theorem not_rightAutodistributive : ¬ RightAutodistributive f := fun k => h <| by
  have := k a e e; rw [(m.neutral e).1, (m.neutral a).2] at this; exact this.symm
end

/-- An element that no other one brings back from its square. -/
theorem not_regular {a : S} (h : ∀ x, f (f a x) a ≠ a) : ¬ Regular f := fun k => by
  obtain ⟨x, k⟩ := k a; exact h x k
theorem not_uniquelyRegular {a : S} (h : ∀ x, f (f a x) a ≠ a) : ¬ UniquelyRegular f := fun k => by
  obtain ⟨x, k, _⟩ := k a; exact h x k.1

end Odbas.Absorbing
