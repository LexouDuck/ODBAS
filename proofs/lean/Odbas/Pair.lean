import Odbas.Binary

/-! Properties of two operations on the same set: the `pair` kind.
`add` is the first operation and `mul` the second, whatever they are called. -/

namespace Odbas.Pair
open Binary
variable {S : Type u} (add mul : S → S → S)

abbrev LeftDistributive : Prop := ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
abbrev RightDistributive : Prop := ∀ a b c, mul (add b c) a = add (mul b a) (mul c a)
abbrev Distributive : Prop := LeftDistributive add mul ∧ RightDistributive add mul
abbrev Absorptive : Prop := ∀ a b, add a (mul a b) = a ∧ mul a (add a b) = a
abbrev Annihilating : Prop :=
  ∃ z, ∀ a, (add z a = a ∧ add a z = a) ∧ mul z a = z ∧ mul a z = z
/-- `a ⊗ b = −(b ⊗ a)`, where − is the inverse for ⊕. -/
abbrev Anticommutative : Prop := ∃ z, Neutral add z ∧ ∀ a b, add (mul a b) (mul b a) = z
abbrev NonZeroInversible : Prop :=
  ∃ z e, z ≠ e ∧ (∀ a, add z a = a ∧ add a z = a) ∧ (∀ a, mul e a = a ∧ mul a e = a) ∧
    ∀ a, a ≠ z → ∃ b, mul a b = e ∧ mul b a = e

abbrev Semiring : Prop :=
  CommutativeMonoid add ∧ Monoid mul ∧ Distributive add mul ∧ Annihilating add mul
abbrev Ring : Prop := CommutativeGroup add ∧ Monoid mul ∧ Distributive add mul
abbrev CommutativeRing : Prop := Ring add mul ∧ Commutative mul
abbrev DivisionRing : Prop := Ring add mul ∧ NonZeroInversible add mul
abbrev Field : Prop := CommutativeRing add mul ∧ NonZeroInversible add mul
abbrev Lattice : Prop :=
  CommutativeSemigroup add ∧ CommutativeSemigroup mul ∧ Absorptive add mul
abbrev DistributiveLattice : Prop := Lattice add mul ∧ Distributive add mul

end Odbas.Pair
