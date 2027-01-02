import Mathlib.Tactic.Linarith
import Odbas.NearMisses
import Odbas.OpenInterval

/-! (]-1;1[, −…) -/

namespace unary.interval_11_open.neg
open Odbas Odbas.OpenInterval

private theorem inv (a : I) : neg (neg a) = a := Subtype.ext (neg_neg a.1)
private theorem fixed : neg zero = zero := Subtype.ext neg_zero
private theorem ne : neg half ≠ half := fun h => by have := value h; norm_num [neg, half] at this

theorem well_defined : Unary.WellDefined Odbas.OpenInterval.neg := fun _ _ h => congrArg _ h

theorem closed : Unary.Closed Odbas.OpenInterval.neg := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint Odbas.OpenInterval.neg := ⟨zero, fixed⟩

theorem identity : ¬ Unary.Identity Odbas.OpenInterval.neg := fun h => ne (h half)

theorem anti_identity : ¬ Unary.AntiIdentity Odbas.OpenInterval.neg := fun h => h zero fixed

theorem anti_identity_except : Unary.Except.AntiIdentity Odbas.OpenInterval.neg ⟨0, by norm_num⟩ :=
  fun a n h => n (Subtype.ext (by have : -a.1 = a.1 := value h; show a.1 = 0; linarith))

theorem constant : ¬ Unary.Constant Odbas.OpenInterval.neg :=
  fun h => ne ((h half (neg half)).trans (inv half))

theorem involutive : Unary.Involutive Odbas.OpenInterval.neg := inv

theorem idempotent : ¬ Unary.Idempotent Odbas.OpenInterval.neg :=
  fun h => ne ((h half).symm.trans (inv half))

theorem unipotent : ¬ Unary.Unipotent Odbas.OpenInterval.neg := fun h => ne <| by
  have := h (neg half) half; rwa [inv, inv] at this

theorem potent : Unary.Potent Odbas.OpenInterval.neg := fun a => ⟨1, inv _⟩

theorem injective : Unary.Injective Odbas.OpenInterval.neg := fun a b n h => n <| by
  rw [← inv a, ← inv b, h]

theorem surjective : Unary.Surjective Odbas.OpenInterval.neg := fun a => ⟨neg a, inv a⟩

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint Odbas.OpenInterval.neg :=
  ⟨OpenInterval.zero, Subtype.ext neg_zero, fun y h => by
    have h : -y.1 = y.1 := congrArg Subtype.val h
    exact Subtype.ext (by show y.1 = 0; linarith)⟩

end unary.interval_11_open.neg
