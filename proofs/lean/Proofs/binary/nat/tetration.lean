import Mathlib.Tactic.NormNum
import Odbas.NearMisses
import Odbas.Radicable
import Odbas.Tetration

/-! (ℕ, ↑↑) -/

namespace binary.nat.tetration
open Odbas

theorem left_cancellative : ¬ Binary.LeftCancellative (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 1 0 1) (by decide)

theorem right_cancellative : ¬ Binary.RightCancellative (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0 0 1) (by decide)

theorem right_cancellative_except :
    Binary.Except.RightCancellative (Odbas.Tetration.tower : ℕ → ℕ → ℕ) 0 :=
  fun a b c ha hb hc => Tetration.injective ha hb hc

theorem associative : ¬ Binary.Associative (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0 0 0) (by decide)

theorem flexible : ¬ Binary.Flexible (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0 0) (by decide)

theorem commutative : ¬ Binary.Commutative (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0 1) (by decide)

theorem idempotent : ¬ Binary.Idempotent (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0) (by decide)

theorem conservative : ¬ Binary.Conservative (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0 0) (by decide)

theorem unipotent : ¬ Binary.Unipotent (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0 2) (by decide)

theorem left_zeropotent : ¬ Binary.LeftZeropotent (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0 0) (by decide)

theorem right_zeropotent : ¬ Binary.RightZeropotent (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 2 0) (by decide)

theorem left_unar : ¬ Binary.LeftUnar (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0 0 1) (by decide)

theorem right_unar : ¬ Binary.RightUnar (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 1 0 1) (by decide)

theorem left_zero : ¬ Binary.LeftZero (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0 0) (by decide)

theorem right_zero : ¬ Binary.RightZero (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0 0) (by decide)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0 0 0) (by decide)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 2 2 0) (by decide)

theorem left_alternative : ¬ Binary.LeftAlternative (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0 0) (by decide)

theorem right_alternative : ¬ Binary.RightAlternative (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0 0) (by decide)

theorem moufang : ¬ Binary.Moufang (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0 0 1) (by decide)

theorem left_semimedial : ¬ Binary.LeftSemimedial (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0 1 0) (by decide)

theorem right_semimedial : ¬ Binary.RightSemimedial (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0 0 1) (by decide)

theorem medial : ¬ Binary.Medial (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0 0 1 0) (by decide)

theorem jordan_identity : ¬ Binary.JordanIdentity (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 2 0) (by decide)

theorem central : ¬ Binary.Central (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 0 0 0) (by decide)

theorem power_associative : ¬ Binary.PowerAssociative (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => absurd (h 2 0 1) (by decide)

theorem closed : Binary.Closed (Odbas.Tetration.tower : ℕ → ℕ → ℕ) := fun _ _ => ⟨_, rfl⟩

theorem well_defined : Binary.WellDefined (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  by rintro _ _ _ _ rfl rfl; rfl

theorem right_unital : Binary.RightUnital (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  ⟨1, fun a => pow_one a, fun e h => Tetration.only_one (h 2)⟩

theorem left_unital : ¬ Binary.LeftUnital (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun ⟨e, h, _⟩ => absurd (h 0) (by rw [Tetration.zero_right]; decide)

theorem weakly_inversible : ¬ Binary.WeaklyInversible (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun ⟨e, h, i⟩ => by
  rcases h with h | h
  · exact absurd (h 0) (by rw [Tetration.zero_right]; decide)
  · obtain rfl := Tetration.only_one (h 2)
    obtain ⟨b, h1, h2⟩ := i 3
    obtain rfl := Tetration.only_zero h1
    exact absurd h2 (by decide)

theorem regular : ¬ Binary.Regular (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => by obtain ⟨x, h⟩ := h 0; exact absurd h (by rw [Tetration.zero_right]; decide)

theorem left_absorbant : Binary.LeftAbsorbant (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  ⟨1, Tetration.one_left⟩

theorem right_absorbant : ¬ Binary.RightAbsorbant (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun ⟨z, h⟩ => by
  have h1 := h 1; rw [Tetration.one_left] at h1; subst h1; exact absurd (h 2) (by decide)

theorem left_divisible : ¬ Binary.LeftDivisible (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => by obtain ⟨x, h, _⟩ := h 0 0; exact absurd h (by rw [Tetration.zero_right]; decide)

theorem right_divisible : ¬ Binary.RightDivisible (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  fun h => by obtain ⟨x, h, _⟩ := h 1 0; rw [Tetration.one_left] at h; exact one_ne_zero h

theorem radicable : ¬ Binary.Radicable (Odbas.Tetration.tower : ℕ → ℕ → ℕ) :=
  Radicable.not_square fun x => Radicable.tower_self x

end binary.nat.tetration
