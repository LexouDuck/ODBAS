import Odbas.NearMisses
import Odbas.SymmetricInterval

/-! ([-1;1], √(1−…²)) -/

namespace unary.interval_11.circle_height
open Odbas Odbas.SymmetricInterval

private theorem two : one ≠ zero := fun h => one_ne_zero (value h)
private theorem ne : minus ≠ one := fun h => by have := value h; norm_num [minus, one] at this
private theorem never (a : I) : complement a ≠ minus := fun h => by
  have : √(1 - a.1 ^ 2) = -1 := value h
  linarith [Real.sqrt_nonneg (1 - a.1 ^ 2)]

theorem well_defined : Unary.WellDefined Odbas.SymmetricInterval.complement :=
  fun _ _ h => congrArg _ h

theorem closed : Unary.Closed Odbas.SymmetricInterval.complement := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint Odbas.SymmetricInterval.complement :=
  ⟨diagonal, complement_diagonal⟩

theorem identity : ¬ Unary.Identity Odbas.SymmetricInterval.complement :=
  fun h => two (at_zero.symm.trans (h zero))

theorem anti_identity : ¬ Unary.AntiIdentity Odbas.SymmetricInterval.complement :=
  fun h => h diagonal complement_diagonal

theorem anti_identity_except :
    Unary.Except.AntiIdentity Odbas.SymmetricInterval.complement diagonal :=
  fun _ n h => n (only_diagonal h)

theorem constant : ¬ Unary.Constant Odbas.SymmetricInterval.complement :=
  fun h => two (at_zero.symm.trans ((h zero one).trans at_one))

theorem involutive : ¬ Unary.Involutive Odbas.SymmetricInterval.complement :=
  fun h => never _ (h minus)

theorem idempotent : ¬ Unary.Idempotent Odbas.SymmetricInterval.complement := fun h => two <| by
  have := h one; rwa [at_one, at_zero] at this

theorem unipotent : ¬ Unary.Unipotent Odbas.SymmetricInterval.complement := fun h => two <| by
  have := h one zero; rwa [at_one, at_zero, at_one] at this

theorem potent : Unary.Potent Odbas.SymmetricInterval.complement := complement_potent

theorem injective : ¬ Unary.Injective Odbas.SymmetricInterval.complement :=
  fun h => h minus one ne (at_minus.trans at_one.symm)

theorem surjective : ¬ Unary.Surjective Odbas.SymmetricInterval.complement := fun h => by
  obtain ⟨x, h⟩ := h minus; exact never x h

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint Odbas.SymmetricInterval.complement :=
  ⟨SymmetricInterval.diagonal, SymmetricInterval.complement_diagonal, fun _ h => SymmetricInterval.only_diagonal h⟩

end unary.interval_11.circle_height
