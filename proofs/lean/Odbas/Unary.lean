import Odbas.Basic

/-! Properties of a function `f : S → S`: the `unary` kind. Those about limits are in
`Odbas/Analysis.lean`, as they need Mathlib. -/

namespace Odbas.Unary
variable {S : Type u} (f : S → S)

abbrev Closed : Prop := ∀ a, ∃ x, f a = x
abbrev HasFixedPoint : Prop := ∃ x, f x = x
abbrev HasUniqueFixedPoint : Prop := Unique fun x => f x = x
abbrev Identity : Prop := ∀ a, f a = a
abbrev AntiIdentity : Prop := ∀ a, f a ≠ a
abbrev Constant : Prop := ∀ a b, f a = f b
abbrev Involutive : Prop := ∀ a, f (f a) = a
abbrev Idempotent : Prop := ∀ a, f (f a) = f a
/-- `power f a n` is `fⁿ(a)`. -/
abbrev power (a : S) (n : Nat) : S := n.rec a fun _ x => f x
abbrev Potent : Prop := ∀ a, ∃ n, power f a (n + 2) = f a
abbrev EventuallyPeriodic : Prop := ∀ a, ∃ m n, power f a (m + (n + 1)) = power f a m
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

abbrev Even [Neg S] : Prop := ∀ a, f (-a) = f a
abbrev Odd [Neg S] : Prop := ∀ a, f (-a) = -f a
abbrev Periodic [Zero S] [Add S] : Prop := ∃ p : S, p ≠ 0 ∧ ∀ a, f (a + p) = f a
abbrev Additive [Add S] : Prop := ∀ a b, f (a + b) = f a + f b
abbrev Multiplicative [Mul S] : Prop := ∀ a b, f (a * b) = f a * f b
abbrev Exponential [Add S] [Mul S] : Prop := ∀ a b, f (a + b) = f a * f b
abbrev Logarithmic [Add S] [Mul S] : Prop := ∀ a b, f (a * b) = f a + f b
abbrev Extensive [LE S] : Prop := ∀ a, a ≤ f a
abbrev ClosureOperator [LE S] : Prop := Extensive f ∧ Increasing f ∧ Idempotent f
abbrev Bounded [LE S] : Prop := ∃ m n, ∀ a, m ≤ f a ∧ f a ≤ n
abbrev Superadditive [Add S] [LE S] : Prop := ∀ a b, f a + f b ≤ f (a + b)
abbrev Concave [Zero S] [One S] [Add S] [Sub S] [Mul S] [LE S] : Prop :=
  ∀ a b t : S, 0 ≤ t ∧ t ≤ 1 → t * f a + (1 - t) * f b ≤ f (t * a + (1 - t) * b)
abbrev Subadditive [Add S] [LE S] : Prop := ∀ a b, f (a + b) ≤ f a + f b
abbrev Convex [Zero S] [One S] [Add S] [Sub S] [Mul S] [LE S] : Prop :=
  ∀ a b t : S, 0 ≤ t ∧ t ≤ 1 → f (t * a + (1 - t) * b) ≤ t * f a + (1 - t) * f b

end Odbas.Unary
