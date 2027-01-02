import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.NearMisses
import Odbas.UnitInterval

/-! ([0;1], ¬…) -/

namespace unary.interval_01.not
open Odbas Odbas.UnitInterval

private theorem inv (a : I) : not (not a) = a := not_not a
private theorem fixed : not half = half := Subtype.ext (by norm_num [UnitInterval.not, half])
private theorem swap : not zero = one := Subtype.ext (by norm_num [UnitInterval.not, zero, one])

theorem well_defined : Unary.WellDefined Odbas.UnitInterval.not := fun _ _ h => congrArg _ h

theorem closed : Unary.Closed Odbas.UnitInterval.not := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint Odbas.UnitInterval.not := ⟨half, fixed⟩

theorem identity : ¬ Unary.Identity Odbas.UnitInterval.not :=
  fun h => ne ((h zero).symm.trans swap)

theorem anti_identity : ¬ Unary.AntiIdentity Odbas.UnitInterval.not := fun h => h half fixed

theorem anti_identity_except : Unary.Except.AntiIdentity Odbas.UnitInterval.not ⟨1 / 2, by norm_num⟩ :=
  fun a n h =>
  n (Subtype.ext (by have : 1 - a.1 = a.1 := congrArg Subtype.val h; show a.1 = 1 / 2; linarith))

theorem constant : ¬ Unary.Constant Odbas.UnitInterval.not := fun h => ne <| by
  rw [← inv zero, ← inv one]; exact h _ _

theorem involutive : Unary.Involutive Odbas.UnitInterval.not := inv

theorem idempotent : ¬ Unary.Idempotent Odbas.UnitInterval.not := fun h => ne <| by
  have := h zero; rwa [inv, swap] at this

theorem unipotent : ¬ Unary.Unipotent Odbas.UnitInterval.not := fun h => ne <| by
  have := h zero one; rwa [inv, inv] at this

theorem potent : Unary.Potent Odbas.UnitInterval.not := fun a => ⟨1, inv _⟩

theorem injective : Unary.Injective Odbas.UnitInterval.not := fun a b n h => n <| by
  rw [← inv a, ← inv b, h]

theorem surjective : Unary.Surjective Odbas.UnitInterval.not := fun a => ⟨not a, inv a⟩

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint Odbas.UnitInterval.not :=
  ⟨⟨1 / 2, by norm_num⟩, Subtype.ext (by show (1 : ℝ) - 1 / 2 = 1 / 2; norm_num), fun y h => by
    have h : 1 - y.1 = y.1 := congrArg Subtype.val h
    exact Subtype.ext (by show y.1 = 1 / 2; linarith)⟩

end unary.interval_01.not
