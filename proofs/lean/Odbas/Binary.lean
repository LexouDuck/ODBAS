import Odbas.Basic

/-! Properties of an operation `op : S → S → S`: the `binary` kind.

`op` is total by its very type. Do not register a partial operation (ℕ −, ℤ ÷, …) through
Lean's totalised version: `Nat.sub 2 3 = 0`, so the proofs would be about something else. -/

namespace Odbas.Binary
variable {S : Type u} (op : S → S → S)

abbrev Closed : Prop := ∀ a b, ∃ c, op a b = c
abbrev Unital : Prop := Unique fun e => ∀ a, op a e = a ∧ op e a = a
abbrev LeftUnital : Prop := Unique fun e => ∀ a, op e a = a
abbrev RightUnital : Prop := Unique fun e => ∀ a, op a e = a
/-- `e` is neutral. Inverses are relative to such an `e`, which is unique. -/
abbrev Neutral (e : S) : Prop := ∀ a, op a e = a ∧ op e a = a
abbrev Inversible : Prop := ∃ e, Neutral op e ∧ ∀ a, ∃ b, op a b = e ∧ op b a = e
abbrev LeftInversible : Prop := ∃ e, Neutral op e ∧ ∀ a, ∃ b, op b a = e
abbrev RightInversible : Prop := ∃ e, Neutral op e ∧ ∀ a, ∃ b, op a b = e
/-- Inversible, but `e` need only be neutral on one side. This is how every number is its own
inverse for subtraction: `a − a = 0`, and `a − 0 = a`. -/
abbrev WeaklyInversible : Prop :=
  ∃ e, ((∀ a, op e a = a) ∨ (∀ a, op a e = a)) ∧ ∀ a, ∃ b, op a b = e ∧ op b a = e
abbrev LeftCancellative : Prop := ∀ a b c, op a b = op a c → b = c
abbrev RightCancellative : Prop := ∀ a b c, op b a = op c a → b = c
abbrev Cancellative : Prop := LeftCancellative op ∧ RightCancellative op
abbrev Associative : Prop := ∀ a b c, op (op a b) c = op a (op b c)
abbrev Flexible : Prop := ∀ a b, op (op a b) a = op a (op b a)
abbrev Commutative : Prop := ∀ a b, op a b = op b a
abbrev Centerless : Prop := ∃ e, Neutral op e ∧ ∀ z, (∀ a, op z a = op a z) → z = e
/-- `a ○ b = (b ○ a)⁻¹` -/
abbrev Anticommutative : Prop := ∃ e, Neutral op e ∧ ∀ a b, op (op a b) (op b a) = e
/-- `a ○ b = b⁻¹ ○ a` -/
abbrev LeftAnticommutative : Prop := ∃ e, Neutral op e ∧
  ∀ b, ∃ c, (op b c = e ∧ op c b = e) ∧ ∀ a, op a b = op c a
/-- `a ○ b = b ○ a⁻¹` -/
abbrev RightAnticommutative : Prop := ∃ e, Neutral op e ∧
  ∀ a, ∃ c, (op a c = e ∧ op c a = e) ∧ ∀ b, op a b = op b c
abbrev Absorbant : Prop := ∃ z, ∀ a, op a z = z ∧ op z a = z
abbrev LeftAbsorbant : Prop := ∃ z, ∀ a, op z a = z
abbrev RightAbsorbant : Prop := ∃ z, ∀ a, op a z = z
abbrev Idempotent : Prop := ∀ a, op a a = a
abbrev Conservative : Prop := ∀ a b, op a b = a ∨ op a b = b
abbrev Unipotent : Prop := ∀ a b, op a a = op b b
/-- `power op a n` is `aⁿ⁺¹`: without a neutral element there is no `a⁰`. -/
abbrev power (a : S) (n : Nat) : S := n.rec a fun _ x => op x a
abbrev Periodic : Prop := ∃ e, Neutral op e ∧ ∀ a, ∃ n, power op a n = e
abbrev LeftZeropotent : Prop := ∀ a b, op b (op a a) = op a a
abbrev RightZeropotent : Prop := ∀ a b, op (op a a) b = op a a
abbrev Zeropotent : Prop := LeftZeropotent op ∧ RightZeropotent op
abbrev WellDefined : Prop := ∀ a b c d, a = c → b = d → op a b = op c d
abbrev LeftUnar : Prop := ∀ a b c, op a b = op a c
abbrev RightUnar : Prop := ∀ a b c, op b a = op c a
abbrev Unar : Prop := LeftUnar op ∧ RightUnar op
abbrev LeftZero : Prop := ∀ a b, op a b = a
abbrev RightZero : Prop := ∀ a b, op a b = b
abbrev LeftAutodistributive : Prop := ∀ a b c, op a (op b c) = op (op a b) (op a c)
abbrev RightAutodistributive : Prop := ∀ a b c, op (op b c) a = op (op b a) (op c a)
abbrev Autodistributive : Prop := LeftAutodistributive op ∧ RightAutodistributive op
abbrev LeftAlternative : Prop := ∀ a b, op (op a a) b = op a (op a b)
abbrev RightAlternative : Prop := ∀ a b, op (op b a) a = op b (op a a)
abbrev Alternative : Prop := LeftAlternative op ∧ RightAlternative op
/-- With `power op a m` for `aᵐ⁺¹`: aᵐ⁺¹ ○ aⁿ⁺¹ = aᵐ⁺ⁿ⁺². -/
abbrev PowerAssociative : Prop :=
  ∀ a m n, op (power op a m) (power op a n) = power op a (m + n + 1)
abbrev Moufang : Prop := ∀ a b c, op a (op b (op a c)) = op (op (op a b) a) c
abbrev LeftSemimedial : Prop := ∀ a b c, op (op a a) (op b c) = op (op a b) (op a c)
abbrev RightSemimedial : Prop := ∀ a b c, op (op b c) (op a a) = op (op b a) (op c a)
abbrev Semimedial : Prop := LeftSemimedial op ∧ RightSemimedial op
abbrev Medial : Prop := ∀ a b c d, op (op a b) (op c d) = op (op a c) (op b d)
abbrev JordanIdentity : Prop := ∀ a b, op (op a b) (op a a) = op a (op b (op a a))
abbrev Central : Prop := ∀ a b c, op (op a b) (op b c) = b
abbrev Regular : Prop := ∀ a, ∃ x, op (op a x) a = a
abbrev UniquelyRegular : Prop :=
  ∀ a, Unique fun x => op (op a x) a = a ∧ op (op x a) x = x
abbrev LeftDivisible : Prop := ∀ a b, Unique fun x => op x a = b
abbrev RightDivisible : Prop := ∀ a b, Unique fun y => op a y = b
abbrev Divisible : Prop := LeftDivisible op ∧ RightDivisible op

abbrev PartialMagma : Prop := let _ := op; True
abbrev Semigroupoid : Prop := Associative op
abbrev SmallCategory : Prop := Associative op ∧ Unital op
abbrev Groupoid : Prop := Associative op ∧ Unital op ∧ Inversible op
abbrev CommutativeGroupoid : Prop := Groupoid op ∧ Commutative op
abbrev Magma : Prop := Closed op
abbrev CommutativeMagma : Prop := Magma op ∧ Commutative op
abbrev Quasigroup : Prop := Magma op ∧ Divisible op
abbrev CommutativeQuasigroup : Prop := Quasigroup op ∧ Commutative op
abbrev AssociativeQuasigroup : Prop := Quasigroup op ∧ Associative op
abbrev CommutativeAssociativeQuasigroup : Prop :=
  Quasigroup op ∧ Associative op ∧ Commutative op
abbrev UnitalMagma : Prop := Magma op ∧ Unital op
abbrev CommutativeUnitalMagma : Prop := UnitalMagma op ∧ Commutative op
abbrev Loop : Prop := Quasigroup op ∧ Unital op
abbrev CommutativeLoop : Prop := Loop op ∧ Commutative op
abbrev MoufangLoop : Prop := Loop op ∧ Moufang op
abbrev Semigroup : Prop := Magma op ∧ Associative op
abbrev CommutativeSemigroup : Prop := Semigroup op ∧ Commutative op
abbrev NullSemigroup : Prop := Semigroup op ∧ Unar op
abbrev LeftZeroSemigroup : Prop := Semigroup op ∧ LeftZero op
abbrev RightZeroSemigroup : Prop := Semigroup op ∧ RightZero op
abbrev RegularSemigroup : Prop := Semigroup op ∧ Regular op
abbrev InverseSemigroup : Prop := Semigroup op ∧ UniquelyRegular op
abbrev Band : Prop := Semigroup op ∧ Idempotent op
abbrev Semilattice : Prop := Band op ∧ Commutative op
abbrev Monoid : Prop := Semigroup op ∧ Unital op
abbrev CommutativeMonoid : Prop := Monoid op ∧ Commutative op
abbrev BoundedSemilattice : Prop := Semilattice op ∧ Unital op
abbrev Group : Prop := Monoid op ∧ Inversible op
abbrev CommutativeGroup : Prop := Group op ∧ Commutative op
abbrev BooleanGroup : Prop := Group op ∧ Unipotent op
abbrev Rack : Prop := Magma op ∧ LeftAutodistributive op ∧ RightDivisible op
abbrev Quandle : Prop := Rack op ∧ Idempotent op

/-- What it takes to refute it: an element besides the neutral one, which commutes with all. -/
theorem not_centerless {op : S → S → S} {e z : S} (n : Neutral op e) (c : ∀ a, op z a = op a z)
    (h : z ≠ e) : ¬ Centerless op := fun ⟨f, m, k⟩ =>
  h ((k z c).trans ((k e fun a => (n a).2.trans (n a).1.symm).symm))

end Odbas.Binary
