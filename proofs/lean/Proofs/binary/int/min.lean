import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (ℤ, min) -/

namespace binary.int.min
open Odbas Odbas.Binary

theorem closed : Closed (min : Int → Int → Int) := by intros; grind
theorem left_cancellative : ¬ LeftCancellative (min : Int → Int → Int) :=
  fun h => absurd (h 0 0 1) (by decide)
theorem right_cancellative : ¬ RightCancellative (min : Int → Int → Int) :=
  fun h => absurd (h 0 0 1) (by decide)
theorem associative : Associative (min : Int → Int → Int) := by intros; grind
theorem flexible : Flexible (min : Int → Int → Int) := by intros; grind
theorem commutative : Commutative (min : Int → Int → Int) := by intros; grind
theorem idempotent : Idempotent (min : Int → Int → Int) := by intros; grind
theorem unipotent : ¬ Unipotent (min : Int → Int → Int) := fun h => absurd (h 0 1) (by decide)
theorem left_zeropotent : ¬ LeftZeropotent (min : Int → Int → Int) :=
  fun h => absurd (h 1 0) (by decide)
theorem right_zeropotent : ¬ RightZeropotent (min : Int → Int → Int) :=
  fun h => absurd (h 1 0) (by decide)
theorem well_defined : WellDefined (min : Int → Int → Int) := by intros; grind
theorem left_unar : ¬ LeftUnar (min : Int → Int → Int) := fun h => absurd (h 1 0 1) (by decide)
theorem right_unar : ¬ RightUnar (min : Int → Int → Int) := fun h => absurd (h 1 0 1) (by decide)
theorem left_autodistributive : LeftAutodistributive (min : Int → Int → Int) := by intros; grind
theorem right_autodistributive : RightAutodistributive (min : Int → Int → Int) := by intros; grind
theorem left_alternative : LeftAlternative (min : Int → Int → Int) := by intros; grind
theorem right_alternative : RightAlternative (min : Int → Int → Int) := by intros; grind
theorem left_semimedial : LeftSemimedial (min : Int → Int → Int) := by intros; grind
theorem right_semimedial : RightSemimedial (min : Int → Int → Int) := by intros; grind
theorem medial : Medial (min : Int → Int → Int) := by intros; grind
theorem jordan_identity : JordanIdentity (min : Int → Int → Int) := by intros; grind

theorem left_unital : ¬ LeftUnital (min : Int → Int → Int) :=
  fun ⟨e, h, _⟩ => by have := h (e + 1); omega

theorem weakly_inversible : ¬ WeaklyInversible (min : Int → Int → Int) := by
  intro ⟨e, n, _⟩
  cases n with
  | inl n => have := n (e + 1); omega
  | inr n => have := n (e + 1); omega

theorem left_absorbant : ¬ LeftAbsorbant (min : Int → Int → Int) :=
  fun ⟨z, h⟩ => by have := h (z - 1); omega

theorem left_divisible : ¬ LeftDivisible (min : Int → Int → Int) :=
  fun h => have ⟨x, hx, _⟩ := h 0 1; by have : min x 0 = 1 := hx; omega
theorem left_zero : ¬ LeftZero (min : Int → Int → Int) := fun h => absurd (h 1 0) (by decide)
theorem right_zero : ¬ RightZero (min : Int → Int → Int) := fun h => absurd (h 0 1) (by decide)
theorem conservative : Conservative (min : Int → Int → Int) := by intros; grind
theorem central : ¬ Central (min : Int → Int → Int) := fun h => absurd (h 0 1 0) (by decide)
theorem moufang : Moufang (min : Int → Int → Int) := by intros; grind

-- Not proved here, though the rules may settle it: unital, right-unital, inversible, right-inversible, absorbant, right-absorbant, right-divisible

theorem rigid : ¬ Binary.Rigid (min : Int → Int → Int) :=
  Symmetries.not_rigid_pair (· + 1) (· - 1) (by intros; omega) (by intros; omega) (by intros; omega) (a := 0) (by decide)

end binary.int.min
