import Odbas.NearMisses
import Odbas.OpenInterval
import Odbas.Twice

/-! (]-1;1[, |…|) -/

namespace unary.interval_11_open.abs
open Odbas Odbas.OpenInterval

private theorem at_zero : abs zero = zero := Subtype.ext abs_zero
private theorem at_one : abs half = half := Subtype.ext (by show |(1 : ℝ) / 2| = 1 / 2; norm_num [abs_of_pos])
private theorem at_minus : abs minus = half := Subtype.ext (by show |(-1 : ℝ) / 2| = 1 / 2; norm_num [abs_div])
private theorem twice (a : I) : abs (abs a) = abs a := Subtype.ext (abs_abs a.1)
private theorem two : half ≠ zero := half_ne
private theorem ne : minus ≠ half := fun h => by have := value h; norm_num [minus, half] at this
private theorem never (a : I) : abs a ≠ minus := fun h => by
  have : |a.1| = -1 / 2 := value h
  linarith [abs_nonneg a.1]

theorem well_defined : Unary.WellDefined Odbas.OpenInterval.abs := fun _ _ h => congrArg _ h

theorem closed : Unary.Closed Odbas.OpenInterval.abs := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint Odbas.OpenInterval.abs := ⟨zero, at_zero⟩

theorem identity : ¬ Unary.Identity Odbas.OpenInterval.abs := fun h => never minus (h minus)

theorem anti_identity : ¬ Unary.AntiIdentity Odbas.OpenInterval.abs :=
  fun h => h zero at_zero

theorem constant : ¬ Unary.Constant Odbas.OpenInterval.abs :=
  fun h => two (at_one.symm.trans ((h half zero).trans at_zero))

theorem involutive : ¬ Unary.Involutive Odbas.OpenInterval.abs := fun h => never _ (h minus)

theorem idempotent : Unary.Idempotent Odbas.OpenInterval.abs := twice

theorem unipotent : ¬ Unary.Unipotent Odbas.OpenInterval.abs := fun h => two <| by
  have := h half zero; rwa [twice, twice, at_one, at_zero] at this

theorem potent : Unary.Potent Odbas.OpenInterval.abs := fun a => ⟨0, twice a⟩

theorem injective : ¬ Unary.Injective Odbas.OpenInterval.abs :=
  fun h => h minus half ne (at_minus.trans at_one.symm)

theorem surjective : ¬ Unary.Surjective Odbas.OpenInterval.abs := fun h => by
  obtain ⟨x, h⟩ := h minus; exact never x h

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Odbas.OpenInterval.abs :=
  Twice.two OpenInterval.zero OpenInterval.half (Subtype.ext abs_zero) (Subtype.ext (abs_of_pos one_half_pos)) (OpenInterval.half_ne.symm)

end unary.interval_11_open.abs
