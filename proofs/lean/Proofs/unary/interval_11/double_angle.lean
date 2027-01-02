import Odbas.ComplexOrbits
import Odbas.NearMisses
import Odbas.SymmetricInterval
import Odbas.Twice

/-! ([-1;1], 2…²−1) -/

namespace unary.interval_11.double_angle
open Odbas Odbas.SymmetricInterval

private theorem from_zero : double zero = minus := Subtype.ext (by norm_num [double, zero, minus])
private theorem from_one : double one = one := Subtype.ext (by norm_num [double, one])
private theorem from_minus : double minus = one := Subtype.ext (by norm_num [double, one, minus])
private theorem ne : one ≠ minus := fun h => by have := value h; norm_num [minus, one] at this
private theorem ne_zero : one ≠ zero := fun h => one_ne_zero (value h)

theorem well_defined : Unary.WellDefined Odbas.SymmetricInterval.double :=
  fun _ _ h => congrArg _ h

theorem closed : Unary.Closed Odbas.SymmetricInterval.double := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint Odbas.SymmetricInterval.double := ⟨one, from_one⟩

theorem identity : ¬ Unary.Identity Odbas.SymmetricInterval.double :=
  fun h => ne (from_minus.symm.trans (h minus))

theorem anti_identity : ¬ Unary.AntiIdentity Odbas.SymmetricInterval.double :=
  fun h => h one from_one

theorem constant : ¬ Unary.Constant Odbas.SymmetricInterval.double :=
  fun h => ne (from_one.symm.trans ((h one zero).trans from_zero))

theorem involutive : ¬ Unary.Involutive Odbas.SymmetricInterval.double := fun h => ne_zero <| by
  have := h zero; rwa [from_zero, from_minus] at this

theorem idempotent : ¬ Unary.Idempotent Odbas.SymmetricInterval.double := fun h => ne <| by
  have := h zero; rwa [from_zero, from_minus] at this

theorem unipotent : ¬ Unary.Unipotent Odbas.SymmetricInterval.double := fun h => by
  -- 1/2 goes to −1/2, which stays there
  have := value (h ⟨1 / 2, by norm_num⟩ one); norm_num [double, one] at this

theorem potent : ¬ Unary.Potent Odbas.SymmetricInterval.double := double_not_potent

theorem injective : ¬ Unary.Injective Odbas.SymmetricInterval.double :=
  fun h => h minus one ne.symm (from_minus.trans from_one.symm)

theorem surjective : Unary.Surjective Odbas.SymmetricInterval.double := double_surjective

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Odbas.SymmetricInterval.double :=
  Twice.two SymmetricInterval.one ⟨-1 / 2, by norm_num⟩ (Subtype.ext (by show (2 : ℝ) * 1 ^ 2 - 1 = 1; norm_num)) (Subtype.ext (by show (2 : ℝ) * (-1 / 2) ^ 2 - 1 = -1 / 2; norm_num)) (fun h => by have h : (1 : ℝ) = -1 / 2 := congrArg Subtype.val h; norm_num at h)

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic Odbas.SymmetricInterval.double :=
  Orbits.double_angle

end unary.interval_11.double_angle
