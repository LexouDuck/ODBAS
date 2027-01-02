import Mathlib.Tactic.Linarith
import Odbas.NearMisses
import Odbas.SymmetricInterval

/-! ([-1;1], −…) -/

namespace unary.interval_11.neg
open Odbas Odbas.SymmetricInterval

private theorem inv (a : I) : neg (neg a) = a := Subtype.ext (neg_neg a.1)
private theorem fixed : neg zero = zero := Subtype.ext neg_zero
private theorem ne : neg one ≠ one := fun h => by have := value h; norm_num [neg, one] at this

theorem well_defined : Unary.WellDefined Odbas.SymmetricInterval.neg := fun _ _ h => congrArg _ h

theorem closed : Unary.Closed Odbas.SymmetricInterval.neg := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint Odbas.SymmetricInterval.neg := ⟨zero, fixed⟩

theorem identity : ¬ Unary.Identity Odbas.SymmetricInterval.neg := fun h => ne (h one)

theorem anti_identity : ¬ Unary.AntiIdentity Odbas.SymmetricInterval.neg := fun h => h zero fixed

theorem anti_identity_except : Unary.Except.AntiIdentity Odbas.SymmetricInterval.neg ⟨0, by norm_num⟩ :=
  fun a n h => n (Subtype.ext (by have : -a.1 = a.1 := value h; show a.1 = 0; linarith))

theorem constant : ¬ Unary.Constant Odbas.SymmetricInterval.neg :=
  fun h => ne ((h one (neg one)).trans (inv one))

theorem involutive : Unary.Involutive Odbas.SymmetricInterval.neg := inv

theorem idempotent : ¬ Unary.Idempotent Odbas.SymmetricInterval.neg :=
  fun h => ne ((h one).symm.trans (inv one))

theorem unipotent : ¬ Unary.Unipotent Odbas.SymmetricInterval.neg := fun h => ne <| by
  have := h (neg one) one; rwa [inv, inv] at this

theorem potent : Unary.Potent Odbas.SymmetricInterval.neg := fun a => ⟨1, inv _⟩

theorem injective : Unary.Injective Odbas.SymmetricInterval.neg := fun a b n h => n <| by
  rw [← inv a, ← inv b, h]

theorem surjective : Unary.Surjective Odbas.SymmetricInterval.neg := fun a => ⟨neg a, inv a⟩

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint Odbas.SymmetricInterval.neg :=
  ⟨SymmetricInterval.zero, Subtype.ext neg_zero, fun y h => by
    have h : -y.1 = y.1 := congrArg Subtype.val h
    exact Subtype.ext (by show y.1 = 0; linarith)⟩

end unary.interval_11.neg
