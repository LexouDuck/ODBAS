import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (N₅, ∨) -/

namespace binary.n5.join
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Pentagon.join := by decide
theorem closed : Closed Odbas.Pentagon.join := by decide
theorem unital : Unital Odbas.Pentagon.join := by decide
theorem left_unital : LeftUnital Odbas.Pentagon.join := by decide
theorem right_unital : RightUnital Odbas.Pentagon.join := by decide
theorem inversible : ¬ Inversible Odbas.Pentagon.join := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Pentagon.join := by decide
theorem right_inversible : ¬ RightInversible Odbas.Pentagon.join := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Pentagon.join := by decide
theorem regular : Regular Odbas.Pentagon.join := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Pentagon.join := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Pentagon.join := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Pentagon.join := by decide
theorem associative : Associative Odbas.Pentagon.join := by decide
theorem flexible : Flexible Odbas.Pentagon.join := by decide
theorem commutative : Commutative Odbas.Pentagon.join := by decide
theorem centerless : ¬ Centerless Odbas.Pentagon.join := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Pentagon.join := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Pentagon.join := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Pentagon.join := by decide
theorem absorbant : Absorbant Odbas.Pentagon.join := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Pentagon.join := by decide
theorem right_absorbant : RightAbsorbant Odbas.Pentagon.join := by decide
theorem idempotent : Idempotent Odbas.Pentagon.join := by decide
theorem conservative : ¬ Conservative Odbas.Pentagon.join := by decide
theorem unipotent : ¬ Unipotent Odbas.Pentagon.join := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Pentagon.join := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Pentagon.join := by decide
theorem left_unar : ¬ LeftUnar Odbas.Pentagon.join := by decide
theorem right_unar : ¬ RightUnar Odbas.Pentagon.join := by decide
theorem left_zero : ¬ LeftZero Odbas.Pentagon.join := by decide
theorem right_zero : ¬ RightZero Odbas.Pentagon.join := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Pentagon.join := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Pentagon.join := by decide
theorem moufang : Moufang Odbas.Pentagon.join := by decide
theorem left_alternative : LeftAlternative Odbas.Pentagon.join := by decide
theorem right_alternative : RightAlternative Odbas.Pentagon.join := by decide
theorem left_semimedial : LeftSemimedial Odbas.Pentagon.join := by decide
theorem right_semimedial : RightSemimedial Odbas.Pentagon.join := by decide
theorem medial : Medial Odbas.Pentagon.join := by decide
theorem jordan_identity : JordanIdentity Odbas.Pentagon.join := by decide
theorem central : ¬ Central Odbas.Pentagon.join := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Pentagon.join := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Pentagon.join := by decide

-- Not proved here, though the rules may settle it: periodic, power-associative

theorem rigid : Binary.Rigid Odbas.Pentagon.join :=
  fun f g b k h => by
  have inj {x y} (l : f x = f y) : x = y := by rw [← b x, l, b]
  have one (x) : Pentagon.join .«1» x = .«1» ∧ Pentagon.join x .«1» = .«1» ∧ Pentagon.join .«0» x = x ∧ Pentagon.join x .«0» = x := by revert x; decide
  have h0 : f .«1» = .«1» := by
    have := h .«1» (g .«1»); rw [(one _).1, k] at this; exact this.trans (one _).2.1
  have h1 : f .«0» = .«0» := by
    have := h .«0» (g .«0»); rw [(one _).2.2.1, k] at this; exact (this.trans (one _).2.2.2).symm
  -- a and b are one above the other, and c is next to them
  have key : ∀ x y z : Pentagon, (Pentagon.join x y = y ∧ Pentagon.join x z = .«1» ∧ Pentagon.join y z = .«1») → (x ≠ y ∧ x ≠ .«1» ∧ y ≠ .«1» ∧ z ≠ .«1») →
      (x = .a ∧ y = .b ∧ z = .c) := by decide
  have ne {x} (n : x ≠ .«1») : f x ≠ .«1» := fun l => n (inj (l.trans h0.symm))
  obtain ⟨ha, hb, hc⟩ := key (f .a) (f .b) (f .c) ⟨(h .a .b).symm, (h .a .c).symm.trans h0, (h .b .c).symm.trans h0⟩
    ⟨fun l => absurd (inj l) (by decide), ne (by decide), ne (by decide), ne (by decide)⟩
  intro x; cases x <;> assumption

end binary.n5.join
