import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (ℤ, max) -/

namespace binary.int.max
open Odbas Odbas.Binary

theorem closed : Closed (max : Int → Int → Int) := by intros; grind
theorem left_cancellative : ¬ LeftCancellative (max : Int → Int → Int) :=
  fun h => absurd (h 1 0 1) (by decide)
theorem right_cancellative : ¬ RightCancellative (max : Int → Int → Int) :=
  fun h => absurd (h 1 0 1) (by decide)
theorem associative : Associative (max : Int → Int → Int) := by intros; grind
theorem flexible : Flexible (max : Int → Int → Int) := by intros; grind
theorem commutative : Commutative (max : Int → Int → Int) := by intros; grind
theorem idempotent : Idempotent (max : Int → Int → Int) := by intros; grind
theorem unipotent : ¬ Unipotent (max : Int → Int → Int) := fun h => absurd (h 0 1) (by decide)
theorem left_zeropotent : ¬ LeftZeropotent (max : Int → Int → Int) :=
  fun h => absurd (h 0 1) (by decide)
theorem right_zeropotent : ¬ RightZeropotent (max : Int → Int → Int) :=
  fun h => absurd (h 0 1) (by decide)
theorem well_defined : WellDefined (max : Int → Int → Int) := by intros; grind
theorem left_unar : ¬ LeftUnar (max : Int → Int → Int) := fun h => absurd (h 0 0 1) (by decide)
theorem right_unar : ¬ RightUnar (max : Int → Int → Int) := fun h => absurd (h 0 0 1) (by decide)
theorem left_autodistributive : LeftAutodistributive (max : Int → Int → Int) := by intros; grind
theorem right_autodistributive : RightAutodistributive (max : Int → Int → Int) := by intros; grind
theorem left_alternative : LeftAlternative (max : Int → Int → Int) := by intros; grind
theorem right_alternative : RightAlternative (max : Int → Int → Int) := by intros; grind
theorem left_semimedial : LeftSemimedial (max : Int → Int → Int) := by intros; grind
theorem right_semimedial : RightSemimedial (max : Int → Int → Int) := by intros; grind
theorem medial : Medial (max : Int → Int → Int) := by intros; grind
theorem jordan_identity : JordanIdentity (max : Int → Int → Int) := by intros; grind

theorem left_unital : ¬ LeftUnital (max : Int → Int → Int) :=
  fun ⟨e, h, _⟩ => by have := h (e - 1); omega

theorem weakly_inversible : ¬ WeaklyInversible (max : Int → Int → Int) := by
  intro ⟨e, n, _⟩
  cases n with
  | inl n => have := n (e - 1); omega
  | inr n => have := n (e - 1); omega

theorem left_absorbant : ¬ LeftAbsorbant (max : Int → Int → Int) :=
  fun ⟨z, h⟩ => by have := h (z + 1); omega

theorem left_divisible : ¬ LeftDivisible (max : Int → Int → Int) :=
  fun h => have ⟨x, hx, _⟩ := h 1 0; by have : max x 1 = 0 := hx; omega
theorem left_zero : ¬ LeftZero (max : Int → Int → Int) := fun h => absurd (h 0 1) (by decide)
theorem right_zero : ¬ RightZero (max : Int → Int → Int) := fun h => absurd (h 1 0) (by decide)
theorem conservative : Conservative (max : Int → Int → Int) := by intros; grind
theorem central : ¬ Central (max : Int → Int → Int) := fun h => absurd (h 0 0 1) (by decide)
theorem moufang : Moufang (max : Int → Int → Int) := by intros; grind

-- Not proved here, though the rules may settle it: unital, right-unital, inversible, right-inversible, absorbant, right-absorbant, right-divisible

theorem rigid : ¬ Binary.Rigid (max : Int → Int → Int) :=
  Symmetries.not_rigid_pair (· + 1) (· - 1) (by intros; omega) (by intros; omega) (by intros; omega) (a := 0) (by decide)

end binary.int.max
