import Odbas.NearMisses
import Odbas.SymmetricInterval
import Odbas.Twice

/-! ([-1;1], |…|) -/

namespace unary.interval_11.abs
open Odbas Odbas.SymmetricInterval

private theorem at_zero : abs zero = zero := Subtype.ext abs_zero
private theorem at_one : abs one = one := Subtype.ext abs_one
private theorem at_minus : abs minus = one := Subtype.ext (by show |(-1 : ℝ)| = 1; norm_num)
private theorem twice (a : I) : abs (abs a) = abs a := Subtype.ext (abs_abs a.1)
private theorem two : one ≠ zero := fun h => one_ne_zero (value h)
private theorem ne : minus ≠ one := fun h => by have := value h; norm_num [minus, one] at this
private theorem never (a : I) : abs a ≠ minus := fun h => by
  have : |a.1| = -1 := value h
  linarith [abs_nonneg a.1]

theorem well_defined : Unary.WellDefined Odbas.SymmetricInterval.abs := fun _ _ h => congrArg _ h

theorem closed : Unary.Closed Odbas.SymmetricInterval.abs := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint Odbas.SymmetricInterval.abs := ⟨zero, at_zero⟩

theorem identity : ¬ Unary.Identity Odbas.SymmetricInterval.abs := fun h => never minus (h minus)

theorem anti_identity : ¬ Unary.AntiIdentity Odbas.SymmetricInterval.abs :=
  fun h => h zero at_zero

theorem constant : ¬ Unary.Constant Odbas.SymmetricInterval.abs :=
  fun h => two (at_one.symm.trans ((h one zero).trans at_zero))

theorem involutive : ¬ Unary.Involutive Odbas.SymmetricInterval.abs := fun h => never _ (h minus)

theorem idempotent : Unary.Idempotent Odbas.SymmetricInterval.abs := twice

theorem unipotent : ¬ Unary.Unipotent Odbas.SymmetricInterval.abs := fun h => two <| by
  have := h one zero; rwa [twice, twice, at_one, at_zero] at this

theorem potent : Unary.Potent Odbas.SymmetricInterval.abs := fun a => ⟨0, twice a⟩

theorem injective : ¬ Unary.Injective Odbas.SymmetricInterval.abs :=
  fun h => h minus one ne (at_minus.trans at_one.symm)

theorem surjective : ¬ Unary.Surjective Odbas.SymmetricInterval.abs := fun h => by
  obtain ⟨x, h⟩ := h minus; exact never x h

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Odbas.SymmetricInterval.abs :=
  Twice.two SymmetricInterval.zero SymmetricInterval.one (Subtype.ext abs_zero) (Subtype.ext abs_one) (fun h => zero_ne_one (congrArg Subtype.val h))

end unary.interval_11.abs
