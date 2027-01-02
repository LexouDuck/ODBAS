import Odbas.Endorelation
import Odbas.OperationOrder
import Odbas.Partial
import Odbas.PartialNary
import Odbas.PartialUnary

/-! What can still be said of a property that does not hold.

- `Except`: it holds for all elements but one, `out`. With 0 left aside, × on ℚ is cancellative.
  Only the elements that the property is about are never `out`; those that are said to exist, and
  the results, may be.
- `NotUnique`: it says that there is exactly one element of some sort, and there are several.
- `WhereDefined`: the operation is not defined everywhere, and the property holds where it is. In
  `Odbas/Partial.lean`, equations are true when neither side is defined, and so they already say
  that; here are the other ones.

A property that fails for a single element of a small set mostly fails, so `Except` is only used for
infinite sets, or for families such as 𝔽ₚ. -/

namespace Odbas

namespace Endorelation.Except
variable {S : Type u} (R : S → S → Prop) (out : S)

abbrev Universal : Prop := ∀ a b, a ≠ out → b ≠ out → R a b
abbrev Empty : Prop := ∀ a b, a ≠ out → b ≠ out → ¬ R a b
abbrev Identity : Prop := ∀ a b, a ≠ out → b ≠ out → (R a b ↔ a = b)
abbrev AntiIdentity : Prop := ∀ a b, a ≠ out → b ≠ out → (R a b ↔ a ≠ b)
abbrev Reflexive : Prop := ∀ a, a ≠ out → R a a
abbrev AntiReflexive : Prop := ∀ a, a ≠ out → ¬ R a a
abbrev Coreflexive : Prop := ∀ a b, a ≠ out → b ≠ out → R a b → a = b
abbrev AntiCoreflexive : Prop := ∀ a b, a ≠ out → b ≠ out → R a b → a ≠ b
abbrev LeftQuasiReflexive : Prop := ∀ a b, a ≠ out → b ≠ out → R a b → R a a
abbrev RightQuasiReflexive : Prop := ∀ a b, a ≠ out → b ≠ out → R a b → R b b
abbrev Symmetric : Prop := ∀ a b, a ≠ out → b ≠ out → R a b → R b a
abbrev Asymmetric : Prop := ∀ a b, a ≠ out → b ≠ out → R a b → ¬ R b a
abbrev AntiSymmetric : Prop := ∀ a b, a ≠ out → b ≠ out → R a b → R b a → a = b
abbrev AntiAsymmetric : Prop := ∀ a b, a ≠ out → b ≠ out → R a b → R b a → a ≠ b
abbrev Transitive : Prop := ∀ a b c, a ≠ out → b ≠ out → c ≠ out → R a b → R b c → R a c
abbrev AntiTransitive : Prop := ∀ a b c, a ≠ out → b ≠ out → c ≠ out → R a b → R b c → ¬ R a c
abbrev Cotransitive : Prop := ∀ a b c, a ≠ out → b ≠ out → c ≠ out → R a c → R a b ∨ R b c
abbrev QuasiTransitive : Prop :=
  ∀ a b c, a ≠ out → b ≠ out → c ≠ out → R a b → R b c → ¬ R b a → ¬ R c b → R a c ∧ ¬ R c a
abbrev TransitivityOfIncomparability : Prop :=
  ∀ a b c, a ≠ out → b ≠ out → c ≠ out → ¬ R a b ∧ ¬ R b a → ¬ R b c ∧ ¬ R c b → ¬ R a c ∧ ¬ R c a
abbrev LeftTotal : Prop := ∀ a, a ≠ out → ∃ x, R a x
abbrev RightTotal : Prop := ∀ a, a ≠ out → ∃ x, R x a
abbrev LeftUnique : Prop := ∀ a b c, a ≠ out → b ≠ out → c ≠ out → R a b → R c b → a = c
abbrev RightUnique : Prop := ∀ a b c, a ≠ out → b ≠ out → c ≠ out → R a b → R a c → b = c
abbrev LeftEuclidean : Prop := ∀ a b c, a ≠ out → b ≠ out → c ≠ out → R b a → R c a → R b c
abbrev RightEuclidean : Prop := ∀ a b c, a ≠ out → b ≠ out → c ≠ out → R a b → R a c → R b c
abbrev DownwardDirected : Prop := ∀ a b, a ≠ out → b ≠ out → ∃ x, R x a ∧ R x b
abbrev UpwardDirected : Prop := ∀ a b, a ≠ out → b ≠ out → ∃ x, R a x ∧ R b x
abbrev Difunctional : Prop :=
  ∀ a b c d, a ≠ out → b ≠ out → c ≠ out → d ≠ out → R a b → R c b → R c d → R a d
abbrev Dense : Prop := ∀ a b, a ≠ out → b ≠ out → R a b → ∃ x, R a x ∧ R x b
abbrev Complete : Prop := ∀ a b, a ≠ out → b ≠ out → a ≠ b → R a b ∨ R b a
abbrev Comparable : Prop := ∀ a b, a ≠ out → b ≠ out → R a b ∨ R b a
abbrev Incomparable : Prop := ∀ a b, a ≠ out → b ≠ out → ¬ (R a b ∨ R b a)
abbrev Trichotomous : Prop :=
  ∀ a b, a ≠ out → b ≠ out →
    (R a b ∧ ¬ R b a ∧ a ≠ b) ∨ (¬ R a b ∧ R b a ∧ a ≠ b) ∨ (¬ R a b ∧ ¬ R b a ∧ a = b)
abbrev Ferrers : Prop :=
  ∀ a b c d, a ≠ out → b ≠ out → c ≠ out → d ≠ out → R a b → R c d → R a d ∨ R c b
abbrev Semitransitive : Prop :=
  ∀ a b c d, a ≠ out → b ≠ out → c ≠ out → d ≠ out → R a b → R b c → R a d ∨ R d c
abbrev HasLeast : Prop := ∃ m, ∀ a, a ≠ out → R m a
abbrev HasGreatest : Prop := ∃ m, ∀ a, a ≠ out → R a m

end Endorelation.Except

namespace Unary.Except
variable {S : Type u} (f : S → S) (out : S)

abbrev Identity : Prop := ∀ a, a ≠ out → f a = a
abbrev AntiIdentity : Prop := ∀ a, a ≠ out → f a ≠ a
abbrev Constant : Prop := ∀ a b, a ≠ out → b ≠ out → f a = f b
abbrev Involutive : Prop := ∀ a, a ≠ out → f (f a) = a
abbrev Idempotent : Prop := ∀ a, a ≠ out → f (f a) = f a
abbrev Unipotent : Prop := ∀ a b, a ≠ out → b ≠ out → f (f a) = f (f b)
abbrev Injective : Prop := ∀ a b, a ≠ out → b ≠ out → a ≠ b → f a ≠ f b
abbrev Surjective : Prop := ∀ a, a ≠ out → ∃ x, f x = a
abbrev Increasing [LE S] : Prop := ∀ a b, a ≠ out → b ≠ out → a ≤ b → f a ≤ f b
abbrev Decreasing [LE S] : Prop := ∀ a b, a ≠ out → b ≠ out → a ≤ b → f b ≤ f a
abbrev StrictlyIncreasing [LT S] : Prop := ∀ a b, a ≠ out → b ≠ out → a < b → f a < f b
abbrev StrictlyDecreasing [LT S] : Prop := ∀ a b, a ≠ out → b ≠ out → a < b → f b < f a
abbrev Even [Neg S] : Prop := ∀ a, a ≠ out → f (-a) = f a
abbrev Odd [Neg S] : Prop := ∀ a, a ≠ out → f (-a) = -f a
abbrev Periodic [Zero S] [Add S] : Prop := ∃ p : S, p ≠ 0 ∧ ∀ a, a ≠ out → f (a + p) = f a
abbrev Additive [Add S] : Prop := ∀ a b, a ≠ out → b ≠ out → f (a + b) = f a + f b
abbrev Multiplicative [Mul S] : Prop := ∀ a b, a ≠ out → b ≠ out → f (a * b) = f a * f b
abbrev Subadditive [Add S] [LE S] : Prop := ∀ a b, a ≠ out → b ≠ out → f (a + b) ≤ f a + f b

end Unary.Except

namespace Binary.Except
variable {S : Type u} (op : S → S → S) (out : S)

abbrev Unital : Prop := Unique fun e => ∀ a, a ≠ out → op a e = a ∧ op e a = a
abbrev LeftUnital : Prop := Unique fun e => ∀ a, a ≠ out → op e a = a
abbrev RightUnital : Prop := Unique fun e => ∀ a, a ≠ out → op a e = a
abbrev Inversible : Prop := ∃ e, Neutral op e ∧ ∀ a, a ≠ out → ∃ b, op a b = e ∧ op b a = e
abbrev LeftInversible : Prop := ∃ e, Neutral op e ∧ ∀ a, a ≠ out → ∃ b, op b a = e
abbrev RightInversible : Prop := ∃ e, Neutral op e ∧ ∀ a, a ≠ out → ∃ b, op a b = e
abbrev WeaklyInversible : Prop :=
  ∃ e, ((∀ a, a ≠ out → op e a = a) ∨ (∀ a, a ≠ out → op a e = a)) ∧ ∀ a, a ≠ out →
    ∃ b, op a b = e ∧ op b a = e
abbrev LeftCancellative : Prop := ∀ a b c, a ≠ out → b ≠ out → c ≠ out → op a b = op a c → b = c
abbrev RightCancellative : Prop := ∀ a b c, a ≠ out → b ≠ out → c ≠ out → op b a = op c a → b = c
abbrev Associative : Prop := ∀ a b c, a ≠ out → b ≠ out → c ≠ out → op (op a b) c = op a (op b c)
abbrev Flexible : Prop := ∀ a b, a ≠ out → b ≠ out → op (op a b) a = op a (op b a)
abbrev Commutative : Prop := ∀ a b, a ≠ out → b ≠ out → op a b = op b a
abbrev Anticommutative : Prop :=
  ∃ e, Neutral op e ∧ ∀ a b, a ≠ out → b ≠ out → op (op a b) (op b a) = e
abbrev Absorbant : Prop := ∃ z, ∀ a, a ≠ out → op a z = z ∧ op z a = z
abbrev LeftAbsorbant : Prop := ∃ z, ∀ a, a ≠ out → op z a = z
abbrev RightAbsorbant : Prop := ∃ z, ∀ a, a ≠ out → op a z = z
abbrev Idempotent : Prop := ∀ a, a ≠ out → op a a = a
abbrev Conservative : Prop := ∀ a b, a ≠ out → b ≠ out → op a b = a ∨ op a b = b
abbrev Unipotent : Prop := ∀ a b, a ≠ out → b ≠ out → op a a = op b b
abbrev LeftZeropotent : Prop := ∀ a b, a ≠ out → b ≠ out → op b (op a a) = op a a
abbrev RightZeropotent : Prop := ∀ a b, a ≠ out → b ≠ out → op (op a a) b = op a a
abbrev LeftUnar : Prop := ∀ a b c, a ≠ out → b ≠ out → c ≠ out → op a b = op a c
abbrev RightUnar : Prop := ∀ a b c, a ≠ out → b ≠ out → c ≠ out → op b a = op c a
abbrev LeftZero : Prop := ∀ a b, a ≠ out → b ≠ out → op a b = a
abbrev RightZero : Prop := ∀ a b, a ≠ out → b ≠ out → op a b = b
abbrev LeftAutodistributive : Prop :=
  ∀ a b c, a ≠ out → b ≠ out → c ≠ out → op a (op b c) = op (op a b) (op a c)
abbrev RightAutodistributive : Prop :=
  ∀ a b c, a ≠ out → b ≠ out → c ≠ out → op (op b c) a = op (op b a) (op c a)
abbrev LeftAlternative : Prop := ∀ a b, a ≠ out → b ≠ out → op (op a a) b = op a (op a b)
abbrev RightAlternative : Prop := ∀ a b, a ≠ out → b ≠ out → op (op b a) a = op b (op a a)
abbrev PowerAssociative : Prop :=
  ∀ a m n, a ≠ out → op (power op a m) (power op a n) = power op a (m + n + 1)
abbrev Moufang : Prop :=
  ∀ a b c, a ≠ out → b ≠ out → c ≠ out → op a (op b (op a c)) = op (op (op a b) a) c
abbrev LeftSemimedial : Prop :=
  ∀ a b c, a ≠ out → b ≠ out → c ≠ out → op (op a a) (op b c) = op (op a b) (op a c)
abbrev RightSemimedial : Prop :=
  ∀ a b c, a ≠ out → b ≠ out → c ≠ out → op (op b c) (op a a) = op (op b a) (op c a)
abbrev Medial : Prop :=
  ∀ a b c d, a ≠ out → b ≠ out → c ≠ out → d ≠ out → op (op a b) (op c d) = op (op a c) (op b d)
abbrev JordanIdentity : Prop :=
  ∀ a b, a ≠ out → b ≠ out → op (op a b) (op a a) = op a (op b (op a a))
abbrev Central : Prop := ∀ a b c, a ≠ out → b ≠ out → c ≠ out → op (op a b) (op b c) = b
abbrev Regular : Prop := ∀ a, a ≠ out → ∃ x, op (op a x) a = a
abbrev UniquelyRegular : Prop :=
  ∀ a, a ≠ out → Unique fun x => op (op a x) a = a ∧ op (op x a) x = x
abbrev LeftDivisible : Prop := ∀ a b, a ≠ out → b ≠ out → Unique fun x => op x a = b
abbrev RightDivisible : Prop := ∀ a b, a ≠ out → b ≠ out → Unique fun y => op a y = b

end Binary.Except

namespace OperationOrder.Except
open Binary
variable {S : Type u} (op : S → S → S) (R : S → S → Prop) (out : S)

abbrev LeftCompatible : Prop := ∀ a b c, a ≠ out → b ≠ out → c ≠ out → R a b → R (op c a) (op c b)
abbrev RightCompatible : Prop := ∀ a b c, a ≠ out → b ≠ out → c ≠ out → R a b → R (op a c) (op b c)
abbrev PositivelyOrdered : Prop := ∀ a b, a ≠ out → b ≠ out → R a (op a b) ∧ R b (op a b)
abbrev Archimedean : Prop :=
  ∃ e, Neutral op e ∧ ∀ a b, a ≠ out → b ≠ out → R e a → e ≠ a → ∃ n, R b (power op a n)

end OperationOrder.Except

namespace PartialUnary.Except
variable {S : Type u} (f : S → S → Prop) (out : S)

abbrev Closed : Prop := ∀ a, a ≠ out → ∃ x, f a x
abbrev Identity : Prop := ∀ a, a ≠ out → f a a
abbrev AntiIdentity : Prop := ∀ a, a ≠ out → ¬ f a a
abbrev Constant : Prop := ∀ a b v, a ≠ out → b ≠ out → (f a v ↔ f b v)
abbrev Involutive : Prop := ∀ a, a ≠ out → ∃ x, f a x ∧ f x a
abbrev Idempotent : Prop := ∀ a v, a ≠ out → ((∃ x, f a x ∧ f x v) ↔ f a v)
abbrev Potent : Prop := ∀ a, a ≠ out → ∃ n, ∀ v, Power f a (n + 2) v ↔ f a v
abbrev Unipotent : Prop := ∀ a b v, a ≠ out → b ≠ out → ((∃ x, f a x ∧ f x v) ↔ ∃ x, f b x ∧ f x v)
abbrev Injective : Prop := ∀ a b x, a ≠ out → b ≠ out → f a x → f b x → a = b
abbrev Surjective : Prop := ∀ a, a ≠ out → ∃ x, f x a
abbrev Increasing [LE S] : Prop := ∀ a b x y, a ≠ out → b ≠ out → f a x → f b y → a ≤ b → x ≤ y
abbrev Decreasing [LE S] : Prop := ∀ a b x y, a ≠ out → b ≠ out → f a x → f b y → a ≤ b → y ≤ x
abbrev StrictlyIncreasing [LT S] : Prop :=
  ∀ a b x y, a ≠ out → b ≠ out → f a x → f b y → a < b → x < y
abbrev StrictlyDecreasing [LT S] : Prop :=
  ∀ a b x y, a ≠ out → b ≠ out → f a x → f b y → a < b → y < x
abbrev Even [Neg S] : Prop := ∀ a x, a ≠ out → f a x → f (-a) x
abbrev Odd [Neg S] : Prop := ∀ a x, a ≠ out → f a x → f (-a) (-x)
abbrev Periodic [Zero S] [Add S] : Prop := ∃ p : S, p ≠ 0 ∧ ∀ a x, a ≠ out → (f a x ↔ f (a + p) x)
abbrev Additive [Add S] : Prop := ∀ a b x y, a ≠ out → b ≠ out → f a x → f b y → f (a + b) (x + y)
abbrev Multiplicative [Mul S] : Prop :=
  ∀ a b x y, a ≠ out → b ≠ out → f a x → f b y → f (a * b) (x * y)
abbrev Subadditive [Add S] [LE S] : Prop :=
  ∀ a b x y, a ≠ out → b ≠ out → f a x → f b y → ∃ v, f (a + b) v ∧ v ≤ x + y

end PartialUnary.Except

namespace Partial.Except
variable {S : Type u} (op : S → S → S → Prop) (out : S)

abbrev Closed : Prop := ∀ a b, a ≠ out → b ≠ out → ∃ c, op a b c
abbrev Unital : Prop := Unique fun e => ∀ a, a ≠ out → op a e a ∧ op e a a
abbrev LeftUnital : Prop := Unique fun e => ∀ a, a ≠ out → op e a a
abbrev RightUnital : Prop := Unique fun e => ∀ a, a ≠ out → op a e a
abbrev Inversible : Prop := ∃ e, Neutral op e ∧ ∀ a, a ≠ out → ∃ b, op a b e ∧ op b a e
abbrev LeftInversible : Prop := ∃ e, Neutral op e ∧ ∀ a, a ≠ out → ∃ b, op b a e
abbrev RightInversible : Prop := ∃ e, Neutral op e ∧ ∀ a, a ≠ out → ∃ b, op a b e
abbrev WeaklyInversible : Prop :=
  ∃ e, ((∀ a, a ≠ out → op e a a) ∨ (∀ a, a ≠ out → op a e a)) ∧ ∀ a, a ≠ out →
    ∃ b, op a b e ∧ op b a e
abbrev Regular : Prop := ∀ a, a ≠ out → ∃ x y, op a x y ∧ op y a a
abbrev UniquelyRegular : Prop :=
  ∀ a, a ≠ out → Unique fun x => (∃ y, op a x y ∧ op y a a) ∧ ∃ y, op x a y ∧ op y x x
abbrev LeftCancellative : Prop :=
  ∀ a b c x, a ≠ out → b ≠ out → c ≠ out → op a b x → op a c x → b = c
abbrev RightCancellative : Prop :=
  ∀ a b c x, a ≠ out → b ≠ out → c ≠ out → op b a x → op c a x → b = c
abbrev Associative : Prop :=
  ∀ a b c v, a ≠ out → b ≠ out → c ≠ out → ((∃ x, op a b x ∧ op x c v) ↔ ∃ x, op b c x ∧ op a x v)
abbrev Flexible : Prop :=
  ∀ a b v, a ≠ out → b ≠ out → ((∃ x, op a b x ∧ op x a v) ↔ ∃ x, op b a x ∧ op a x v)
abbrev Commutative : Prop := ∀ a b v, a ≠ out → b ≠ out → (op a b v ↔ op b a v)
abbrev Anticommutative : Prop :=
  ∃ e, Neutral op e ∧ ∀ a b, a ≠ out → b ≠ out → ∃ x y, op a b x ∧ op b a y ∧ op x y e
abbrev Absorbant : Prop := ∃ z, ∀ a, a ≠ out → op a z z ∧ op z a z
abbrev LeftAbsorbant : Prop := ∃ z, ∀ a, a ≠ out → op z a z
abbrev RightAbsorbant : Prop := ∃ z, ∀ a, a ≠ out → op a z z
abbrev Idempotent : Prop := ∀ a, a ≠ out → op a a a
abbrev Conservative : Prop := ∀ a b, a ≠ out → b ≠ out → op a b a ∨ op a b b
abbrev Unipotent : Prop := ∀ a b v, a ≠ out → b ≠ out → (op a a v ↔ op b b v)
abbrev PowerAssociative : Prop :=
  ∀ a m n v, a ≠ out →
    ((∃ x y, Power op a m x ∧ Power op a n y ∧ op x y v) ↔ Power op a (m + n + 1) v)
abbrev LeftZeropotent : Prop := ∀ a b v, a ≠ out → b ≠ out → ((∃ x, op a a x ∧ op b x v) ↔ op a a v)
abbrev RightZeropotent : Prop :=
  ∀ a b v, a ≠ out → b ≠ out → ((∃ x, op a a x ∧ op x b v) ↔ op a a v)
abbrev LeftUnar : Prop := ∀ a b c v, a ≠ out → b ≠ out → c ≠ out → (op a b v ↔ op a c v)
abbrev RightUnar : Prop := ∀ a b c v, a ≠ out → b ≠ out → c ≠ out → (op b a v ↔ op c a v)
abbrev LeftZero : Prop := ∀ a b, a ≠ out → b ≠ out → op a b a
abbrev RightZero : Prop := ∀ a b, a ≠ out → b ≠ out → op a b b
abbrev LeftAutodistributive : Prop :=
  ∀ a b c v, a ≠ out → b ≠ out → c ≠ out →
    ((∃ x, op b c x ∧ op a x v) ↔ ∃ x y, op a b x ∧ op a c y ∧ op x y v)
abbrev RightAutodistributive : Prop :=
  ∀ a b c v, a ≠ out → b ≠ out → c ≠ out →
    ((∃ x, op b c x ∧ op x a v) ↔ ∃ x y, op b a x ∧ op c a y ∧ op x y v)
abbrev LeftAlternative : Prop :=
  ∀ a b v, a ≠ out → b ≠ out → ((∃ x, op a a x ∧ op x b v) ↔ ∃ x, op a b x ∧ op a x v)
abbrev RightAlternative : Prop :=
  ∀ a b v, a ≠ out → b ≠ out → ((∃ x, op b a x ∧ op x a v) ↔ ∃ x, op a a x ∧ op b x v)
abbrev Moufang : Prop :=
  ∀ a b c v, a ≠ out → b ≠ out → c ≠ out →
    ((∃ x y, op a c x ∧ op b x y ∧ op a y v) ↔ ∃ x y, op a b x ∧ op x a y ∧ op y c v)
abbrev LeftSemimedial : Prop :=
  ∀ a b c v, a ≠ out → b ≠ out → c ≠ out →
    ((∃ x y, op a a x ∧ op b c y ∧ op x y v) ↔ ∃ x y, op a b x ∧ op a c y ∧ op x y v)
abbrev RightSemimedial : Prop :=
  ∀ a b c v, a ≠ out → b ≠ out → c ≠ out →
    ((∃ x y, op b c x ∧ op a a y ∧ op x y v) ↔ ∃ x y, op b a x ∧ op c a y ∧ op x y v)
abbrev Medial : Prop :=
  ∀ a b c d v, a ≠ out → b ≠ out → c ≠ out → d ≠ out →
    ((∃ x y, op a b x ∧ op c d y ∧ op x y v) ↔ ∃ x y, op a c x ∧ op b d y ∧ op x y v)
abbrev JordanIdentity : Prop :=
  ∀ a b v, a ≠ out → b ≠ out →
    ((∃ x y, op a b x ∧ op a a y ∧ op x y v) ↔ ∃ x y, op a a x ∧ op b x y ∧ op a y v)
abbrev Central : Prop :=
  ∀ a b c, a ≠ out → b ≠ out → c ≠ out → ∃ x y, op a b x ∧ op b c y ∧ op x y b
abbrev LeftDivisible : Prop := ∀ a b, a ≠ out → b ≠ out → Unique fun x => op x a b
abbrev RightDivisible : Prop := ∀ a b, a ≠ out → b ≠ out → Unique fun y => op a y b

end Partial.Except

namespace Binary.NotUnique
variable {S : Type u} (op : S → S → S)

abbrev LeftUnital : Prop := ∃ e, ∀ a, op e a = a
abbrev RightUnital : Prop := ∃ e, ∀ a, op a e = a
abbrev UniquelyRegular : Prop := ∀ a, ∃ x, op (op a x) a = a ∧ op (op x a) x = x
abbrev LeftDivisible : Prop := ∀ a b, ∃ x, op x a = b
abbrev RightDivisible : Prop := ∀ a b, ∃ y, op a y = b

end Binary.NotUnique

namespace Partial.NotUnique
variable {S : Type u} (op : S → S → S → Prop)

abbrev LeftUnital : Prop := ∃ e, ∀ a, op e a a
abbrev RightUnital : Prop := ∃ e, ∀ a, op a e a
abbrev UniquelyRegular : Prop :=
  ∀ a, ∃ x, (∃ y, op a x y ∧ op y a a) ∧ ∃ y, op x a y ∧ op y x x
abbrev LeftDivisible : Prop := ∀ a b, ∃ x, op x a b
abbrev RightDivisible : Prop := ∀ a b, ∃ y, op a y b

end Partial.NotUnique

namespace Partial.WhereDefined
variable {S : Type u} (op : S → S → S → Prop)

/-- Absorbing elements must be defined with something at least. -/
abbrev Absorbant : Prop :=
  ∃ z, (∃ a v, op a z v ∨ op z a v) ∧ ∀ a v, op a z v ∨ op z a v → v = z
abbrev LeftAbsorbant : Prop := ∃ z, (∃ a v, op z a v) ∧ ∀ a v, op z a v → v = z
abbrev RightAbsorbant : Prop := ∃ z, (∃ a v, op a z v) ∧ ∀ a v, op a z v → v = z
abbrev Idempotent : Prop := ∀ a v, op a a v → v = a
abbrev Conservative : Prop := ∀ a b v, op a b v → v = a ∨ v = b
abbrev Unipotent : Prop := ∀ a b u v, op a a u → op b b v → u = v
abbrev LeftZeropotent : Prop := ∀ a b x v, op a a x → op b x v → v = x
abbrev RightZeropotent : Prop := ∀ a b x v, op a a x → op x b v → v = x
abbrev LeftUnar : Prop := ∀ a b c u v, op a b u → op a c v → u = v
abbrev RightUnar : Prop := ∀ a b c u v, op b a u → op c a v → u = v
abbrev LeftZero : Prop := ∀ a b v, op a b v → v = a
abbrev RightZero : Prop := ∀ a b v, op a b v → v = b
abbrev Central : Prop := ∀ a b c x y v, op a b x → op b c y → op x y v → v = b
abbrev LeftInvolutory : Prop := ∀ a b x v, op a b x → op a x v → v = b

end Partial.WhereDefined

namespace PartialNary.WhereDefined
variable {S : Type u} (op : List S → S → Prop)

/-- Something must be defined with the absorbing element. -/
abbrev Absorbant : Prop := ∃ z, (∃ l v, z ∈ l ∧ op l v) ∧ ∀ l v, z ∈ l → op l v → v = z
abbrev Idempotent : Prop := ∀ a n v, op (List.replicate (n + 1) a) v → v = a

end PartialNary.WhereDefined

namespace PartialUnary.WhereDefined
variable {S : Type u} (f : S → S → Prop)

abbrev Identity : Prop := ∀ a v, f a v → v = a
abbrev Constant : Prop := ∀ a b u v, f a u → f b v → u = v
/-- Coming back is always possible, too. -/
abbrev Involutive : Prop := ∀ a v, f a v → f v a
abbrev Unipotent : Prop :=
  ∀ a b u v, (∃ x, f a x ∧ f x u) → (∃ x, f b x ∧ f x v) → u = v

end PartialUnary.WhereDefined

end Odbas
