import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Regular
import Odbas.PartialUnary
import Odbas.Unary

/-! Functions that turn sums into products, or products into sums: to refute it, the values at 0 and at 1 are
often enough. -/

namespace Odbas.SumsProducts
variable {A : Type*} [NonAssocRing A]

/-- f(a) = f(a + 0) = f(a) f(0) = 0. -/
theorem not_exponential {f : A → A} (z : f 0 = 0) (a : A) (n : f a ≠ 0) : ¬ Unary.Exponential f := fun h => n (by
  have := h a 0; rwa [add_zero, z, mul_zero] at this)
theorem not_exponential_zero {f : A → A} (n : f 0 * f 0 ≠ f 0) : ¬ Unary.Exponential f := fun h => n (by
  have := h 0 0; rw [add_zero] at this; exact this.symm)

section
variable {f : A → A → Prop} {a b x y : A}
theorem partial_exponential (h : f a x) (k : f b y) (n : ¬ f (a + b) (x * y)) : ¬ PartialUnary.Exponential f := fun p => n (p _ _ _ _ h k)
theorem partial_exponential_zero (w : PartialUnary.WellDefined f) (z : f 0 0) (h : f a x) (n : x ≠ 0) : ¬ PartialUnary.Exponential f :=
  partial_exponential h z fun k => n (by rw [add_zero, mul_zero] at k; exact w _ _ _ _ rfl h k)
theorem partial_logarithmic (h : f a x) (k : f b y) (n : ¬ f (a * b) (x + y)) : ¬ PartialUnary.Logarithmic f := fun p => n (p _ _ _ _ h k)
/-- f(1) = f(1 × 1) = f(1) + f(1), which is only for 0. -/
theorem partial_logarithmic_one (w : PartialUnary.WellDefined f) (h : f 1 x) (n : x ≠ 0) : ¬ PartialUnary.Logarithmic f :=
  partial_logarithmic h h fun k => n (by rw [mul_one] at k; exact left_eq_add.mp (w _ _ _ _ rfl h k))
end

end Odbas.SumsProducts
