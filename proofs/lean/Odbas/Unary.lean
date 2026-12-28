import Odbas.Basic

/-! Properties of a function `f : S → S`: the `unary` kind. -/

namespace Odbas.Unary
variable {S : Type u} (f : S → S)

abbrev Closed : Prop := ∀ a, ∃ x, f a = x
abbrev HasFixedPoint : Prop := ∃ x, f x = x
abbrev Identity : Prop := ∀ a, f a = a
abbrev AntiIdentity : Prop := ∀ a, f a ≠ a
abbrev Constant : Prop := ∀ a b, f a = f b
abbrev Involutive : Prop := ∀ a, f (f a) = a
abbrev Idempotent : Prop := ∀ a, f (f a) = f a
/-- `power f a n` is `fⁿ(a)`. -/
abbrev power (a : S) (n : Nat) : S := n.rec a fun _ x => f x
abbrev Potent : Prop := ∀ a, ∃ n, power f a (n + 2) = f a
abbrev Unipotent : Prop := ∀ a b, f (f a) = f (f b)
abbrev WellDefined : Prop := ∀ a b, a = b → f a = f b
abbrev Injective : Prop := ∀ a b, a ≠ b → f a ≠ f b
abbrev Surjective : Prop := ∀ a, ∃ x, f x = a
abbrev Bijective : Prop := Injective f ∧ Surjective f

abbrev Increasing [LE S] : Prop := ∀ a b, a ≤ b → f a ≤ f b
abbrev Decreasing [LE S] : Prop := ∀ a b, a ≤ b → f b ≤ f a
abbrev StrictlyIncreasing [LT S] : Prop := ∀ a b, a < b → f a < f b
abbrev StrictlyDecreasing [LT S] : Prop := ∀ a b, a < b → f b < f a
abbrev Monotonic [LE S] : Prop := Increasing f ∨ Decreasing f
abbrev StrictlyMonotonic [LT S] : Prop := StrictlyIncreasing f ∨ StrictlyDecreasing f

end Odbas.Unary
