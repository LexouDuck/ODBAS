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
abbrev Modular : Prop := ∀ a b c, mul a (add b (mul a c)) = add (mul a b) (mul a c)
abbrev Annihilating : Prop :=
  ∃ z, ∀ a, (add z a = a ∧ add a z = a) ∧ mul z a = z ∧ mul a z = z
/-- `a ⊗ b = −(b ⊗ a)`, where − is the inverse for ⊕. -/
abbrev Anticommutative : Prop := ∃ z, Neutral add z ∧ ∀ a b, add (mul a b) (mul b a) = z
abbrev NonZeroInversible : Prop :=
  ∃ z e, z ≠ e ∧ (∀ a, add z a = a ∧ add a z = a) ∧ (∀ a, mul e a = a ∧ mul a e = a) ∧
    ∀ a, a ≠ z → ∃ b, mul a b = e ∧ mul b a = e
abbrev NonTrivial : Prop := ∃ z e, Neutral add z ∧ Neutral mul e ∧ e ≠ z
abbrev NoZeroDivisors : Prop := ∃ z, Neutral add z ∧ ∀ a b, mul a b = z → a = z ∨ b = z
abbrev Complemented : Prop :=
  ∃ z e, Neutral add z ∧ Neutral mul e ∧ ∀ a, ∃ b, add a b = e ∧ mul a b = z

abbrev Semiring : Prop :=
  CommutativeMonoid add ∧ Monoid mul ∧ Distributive add mul ∧ Annihilating add mul
abbrev CommutativeSemiring : Prop := Semiring add mul ∧ Commutative mul
abbrev Rng : Prop := CommutativeGroup add ∧ Semigroup mul ∧ Distributive add mul
abbrev NonassociativeRing : Prop :=
  CommutativeGroup add ∧ Magma mul ∧ Distributive add mul
abbrev NearRing : Prop := Group add ∧ Semigroup mul ∧ RightDistributive add mul
abbrev Ring : Prop := CommutativeGroup add ∧ Monoid mul ∧ Distributive add mul
abbrev CommutativeRing : Prop := Ring add mul ∧ Commutative mul
abbrev BooleanRing : Prop := Ring add mul ∧ Idempotent mul
abbrev Domain : Prop := Ring add mul ∧ NonTrivial add mul ∧ NoZeroDivisors add mul
abbrev IntegralDomain : Prop :=
  CommutativeRing add mul ∧ NonTrivial add mul ∧ NoZeroDivisors add mul
abbrev DivisionRing : Prop := Ring add mul ∧ NonZeroInversible add mul
abbrev Field : Prop := CommutativeRing add mul ∧ NonZeroInversible add mul
abbrev Lattice : Prop :=
  CommutativeSemigroup add ∧ CommutativeSemigroup mul ∧ Absorptive add mul
abbrev BoundedLattice : Prop := Lattice add mul ∧ Unital add ∧ Unital mul
abbrev ModularLattice : Prop := Lattice add mul ∧ Modular add mul
abbrev DistributiveLattice : Prop := Lattice add mul ∧ Distributive add mul
abbrev BooleanAlgebra : Prop := DistributiveLattice add mul ∧ Complemented add mul

end Odbas.Pair
