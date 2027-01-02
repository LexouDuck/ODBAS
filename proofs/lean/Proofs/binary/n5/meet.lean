import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (N₅, ∧) -/

namespace binary.n5.meet
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Pentagon.meet := by decide
theorem closed : Closed Odbas.Pentagon.meet := by decide
theorem unital : Unital Odbas.Pentagon.meet := by decide
theorem left_unital : LeftUnital Odbas.Pentagon.meet := by decide
theorem right_unital : RightUnital Odbas.Pentagon.meet := by decide
theorem inversible : ¬ Inversible Odbas.Pentagon.meet := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Pentagon.meet := by decide
theorem right_inversible : ¬ RightInversible Odbas.Pentagon.meet := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Pentagon.meet := by decide
theorem regular : Regular Odbas.Pentagon.meet := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Pentagon.meet := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Pentagon.meet := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Pentagon.meet := by decide
theorem associative : Associative Odbas.Pentagon.meet := by decide
theorem flexible : Flexible Odbas.Pentagon.meet := by decide
theorem commutative : Commutative Odbas.Pentagon.meet := by decide
theorem centerless : ¬ Centerless Odbas.Pentagon.meet := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Pentagon.meet := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Pentagon.meet := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Pentagon.meet := by decide
theorem absorbant : Absorbant Odbas.Pentagon.meet := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Pentagon.meet := by decide
theorem right_absorbant : RightAbsorbant Odbas.Pentagon.meet := by decide
theorem idempotent : Idempotent Odbas.Pentagon.meet := by decide
theorem conservative : ¬ Conservative Odbas.Pentagon.meet := by decide
theorem unipotent : ¬ Unipotent Odbas.Pentagon.meet := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Pentagon.meet := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Pentagon.meet := by decide
theorem left_unar : ¬ LeftUnar Odbas.Pentagon.meet := by decide
theorem right_unar : ¬ RightUnar Odbas.Pentagon.meet := by decide
theorem left_zero : ¬ LeftZero Odbas.Pentagon.meet := by decide
theorem right_zero : ¬ RightZero Odbas.Pentagon.meet := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Pentagon.meet := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Pentagon.meet := by decide
theorem moufang : Moufang Odbas.Pentagon.meet := by decide
theorem left_alternative : LeftAlternative Odbas.Pentagon.meet := by decide
theorem right_alternative : RightAlternative Odbas.Pentagon.meet := by decide
theorem left_semimedial : LeftSemimedial Odbas.Pentagon.meet := by decide
theorem right_semimedial : RightSemimedial Odbas.Pentagon.meet := by decide
theorem medial : Medial Odbas.Pentagon.meet := by decide
theorem jordan_identity : JordanIdentity Odbas.Pentagon.meet := by decide
theorem central : ¬ Central Odbas.Pentagon.meet := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Pentagon.meet := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Pentagon.meet := by decide

-- Not proved here, though the rules may settle it: periodic, power-associative

theorem rigid : Binary.Rigid Odbas.Pentagon.meet :=
  fun f g b k h => by
  have inj {x y} (l : f x = f y) : x = y := by rw [← b x, l, b]
  have one (x) : Pentagon.meet .«0» x = .«0» ∧ Pentagon.meet x .«0» = .«0» ∧ Pentagon.meet .«1» x = x ∧ Pentagon.meet x .«1» = x := by revert x; decide
  have h0 : f .«0» = .«0» := by
    have := h .«0» (g .«0»); rw [(one _).1, k] at this; exact this.trans (one _).2.1
  have h1 : f .«1» = .«1» := by
    have := h .«1» (g .«1»); rw [(one _).2.2.1, k] at this; exact (this.trans (one _).2.2.2).symm
  -- a and b are one above the other, and c is next to them
  have key : ∀ x y z : Pentagon, (Pentagon.meet x y = x ∧ Pentagon.meet x z = .«0» ∧ Pentagon.meet y z = .«0») → (x ≠ y ∧ x ≠ .«0» ∧ y ≠ .«0» ∧ z ≠ .«0») →
      (x = .a ∧ y = .b ∧ z = .c) := by decide
  have ne {x} (n : x ≠ .«0») : f x ≠ .«0» := fun l => n (inj (l.trans h0.symm))
  obtain ⟨ha, hb, hc⟩ := key (f .a) (f .b) (f .c) ⟨(h .a .b).symm, (h .a .c).symm.trans h0, (h .b .c).symm.trans h0⟩
    ⟨fun l => absurd (inj l) (by decide), ne (by decide), ne (by decide), ne (by decide)⟩
  intro x; cases x <;> assumption

end binary.n5.meet
