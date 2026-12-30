import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Order.Monotone.Basic
import Odbas.Analysis

/-! Functions that are given by a formula, `g`, for the elements of a set `D`: 1/x, for x ≠ 0.

Most properties are refuted by one or two values, which each proof chooses. -/

namespace Odbas.Domains
open PartialUnary
open scoped ContDiff

abbrev on {S : Type*} (D : S → Prop) (g : S → S) (a b : S) : Prop := D a ∧ g a = b

section
variable {S : Type*} {D : S → Prop} {g : S → S}

theorem value {a : S} (h : D a) : on D g a (g a) := ⟨h, rfl⟩
theorem wellDefined : WellDefined (on D g) := by
  rintro a b x y rfl ⟨_, h⟩ ⟨_, k⟩; exact h.symm.trans k
theorem not_closed {a : S} (h : ¬ D a) : ¬ Closed (on D g) := fun k => by
  obtain ⟨_, d, _⟩ := k a; exact h d
theorem not_identity {a : S} (h : ¬ D a) : ¬ Identity (on D g) := fun k => h (k a).1
theorem not_involutive {a : S} (h : ¬ D a) : ¬ Involutive (on D g) := fun k => by
  obtain ⟨_, ⟨d, _⟩, _⟩ := k a; exact h d
theorem not_antiIdentity {a : S} (h : on D g a a) : ¬ AntiIdentity (on D g) := fun k => k a h
theorem not_constant {a b x : S} (h : on D g a x) (k : ¬ on D g b x) : ¬ Constant (on D g) :=
  fun c => k ((c a b x).mp h)
/-- The value at `a` is defined, but nothing can be done with it. -/
theorem not_idempotent {a x : S} (h : on D g a x) (k : ¬ on D g x x) : ¬ Idempotent (on D g) :=
  fun c => by
    obtain ⟨y, p, q⟩ := (c a x).mpr h
    obtain rfl := wellDefined a a y x rfl p h
    exact k q
theorem not_unipotent {a x y b : S} (h : on D g a x) (k : on D g x y) (n : ¬ D b) :
    ¬ Unipotent (on D g) := fun c => by
  obtain ⟨_, p, _⟩ := (c a b y).mp ⟨x, h, k⟩; exact n p.1
theorem not_unipotent_where {a b x y u v : S} (h1 : on D g a x) (h2 : on D g x u) (k1 : on D g b y)
    (k2 : on D g y v) (n : u ≠ v) : ¬ WhereDefined.Unipotent (on D g) := fun c =>
  n (c a b u v ⟨x, h1, h2⟩ ⟨y, k1, k2⟩)
/-- The value at `a` is defined, but nothing can be done with it. -/
theorem not_potent {a x : S} (h : on D g a x) (n : ¬ D x) : ¬ Potent (on D g) := fun p => by
  obtain ⟨m, p⟩ := p a
  have : ∀ m y, ¬ Power (on D g) a (m + 2) y := fun m => by
    induction m with
    | zero =>
      rintro y ⟨z, ⟨w, rfl, k⟩, l⟩
      obtain rfl := wellDefined w w z x rfl k h
      exact n l.1
    | succ m ih => rintro y ⟨z, k, _⟩; exact ih z k
  exact this m x ((p x).mpr h)
/-- Nothing gives `a`, so that one never comes back to it. -/
theorem not_potent_of_injective {a x : S} (i : Injective (on D g)) (h : on D g a x)
    (n : ∀ y, ¬ on D g y a) : ¬ Potent (on D g) := fun p => by
  obtain ⟨m, p⟩ := p a
  obtain ⟨y, ⟨z, _, k⟩, l⟩ := (p x).mpr h
  obtain rfl := i y a x l h
  exact n z k
theorem not_increasing [Preorder S] {a b x y : S} (h : on D g a x) (k : on D g b y) (l : a ≤ b)
    (n : ¬ x ≤ y) : ¬ Increasing (on D g) := fun c => n (c a b x y h k l)
theorem not_decreasing [Preorder S] {a b x y : S} (h : on D g a x) (k : on D g b y) (l : a ≤ b)
    (n : ¬ y ≤ x) : ¬ Decreasing (on D g) := fun c => n (c a b x y h k l)
theorem not_strictlyIncreasing [Preorder S] {a b x y : S} (h : on D g a x) (k : on D g b y)
    (l : a < b) (n : ¬ x < y) : ¬ StrictlyIncreasing (on D g) := fun c => n (c a b x y h k l)
theorem not_strictlyDecreasing [Preorder S] {a b x y : S} (h : on D g a x) (k : on D g b y)
    (l : a < b) (n : ¬ y < x) : ¬ StrictlyDecreasing (on D g) := fun c => n (c a b x y h k l)
theorem not_even [Neg S] {a x : S} (h : on D g a x) (k : ¬ on D g (-a) x) : ¬ Even (on D g) :=
  fun c => k (c a x h)
theorem not_odd [Neg S] {a x : S} (h : on D g a x) (k : ¬ on D g (-a) (-x)) : ¬ Odd (on D g) :=
  fun c => k (c a x h)
theorem not_periodic [AddGroup S] {a x : S} (i : Injective (on D g)) (h : on D g a x) :
    ¬ Periodic (on D g) := fun ⟨p, p0, c⟩ => p0 <| by
  have := i a (a + p) x h ((c a x).mp h)
  exact left_eq_add.mp this
theorem not_additive [Add S] {a b x y : S} (h : on D g a x) (k : on D g b y)
    (n : ¬ on D g (a + b) (x + y)) : ¬ Additive (on D g) := fun c => n (c a b x y h k)
theorem not_multiplicative [Mul S] {a b x y : S} (h : on D g a x) (k : on D g b y)
    (n : ¬ on D g (a * b) (x * y)) : ¬ Multiplicative (on D g) := fun c => n (c a b x y h k)
theorem not_subadditive [Add S] [LE S] {a b x y : S} (h : on D g a x) (k : on D g b y)
    (n : D (a + b) → ¬ g (a + b) ≤ x + y) : ¬ Subadditive (on D g) := fun c => by
  obtain ⟨v, ⟨d, e⟩, l⟩ := c a b x y h k; exact n d (e ▸ l)
theorem not_convex [Zero S] [One S] [Add S] [Sub S] [Mul S] [LE S] {a b t x y : S}
    (h : on D g a x) (k : on D g b y) (l : 0 ≤ t ∧ t ≤ 1)
    (n : D (t * a + (1 - t) * b) → ¬ g (t * a + (1 - t) * b) ≤ t * x + (1 - t) * y) :
    ¬ Convex (on D g) := fun c => by
  obtain ⟨v, ⟨d, e⟩, m⟩ := c a b t x y h k l; exact n d (e ▸ m)
end

/-! ### Limits -/

section
variable {S : Type*} {D : S → Prop} {g : S → S}

theorem domain_eq : domain (on D g) = {a | D a} := Set.ext fun a =>
  ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
theorem extends_self : Extends (on D g) g := fun _ _ h => h.2
theorem continuous [TopologicalSpace S] (h : ContinuousOn g {a | D a}) : PartialUnary.Continuous (on D g) :=
  ⟨g, extends_self, by rwa [domain_eq]⟩
variable [NontriviallyNormedField S]
theorem differentiable (h : DifferentiableOn S g {a | D a}) : Differentiable (on D g) :=
  ⟨g, extends_self, by rwa [domain_eq]⟩
theorem continuouslyDifferentiable (h : ContDiffOn S 1 g {a | D a}) :
    ContinuouslyDifferentiable (on D g) := ⟨g, extends_self, by rwa [domain_eq]⟩
theorem smooth (h : ContDiffOn S ∞ g {a | D a}) : Smooth (on D g) :=
  ⟨g, extends_self, by rwa [domain_eq]⟩
theorem analytic (h : AnalyticOn S g {a | D a}) : Analytic (on D g) :=
  ⟨g, extends_self, by rwa [domain_eq]⟩

/-- All of these at once. -/
structure Regular (D : S → Prop) (g : S → S) : Prop where
  at' (a : S) : D a → ContDiffAt S ω g a

section
variable (r : Regular D g)
include r
theorem Regular.continuous : PartialUnary.Continuous (on D g) :=
  Domains.continuous fun a h => (r.at' a h).continuousAt.continuousWithinAt
theorem Regular.differentiable : Differentiable (on D g) :=
  Domains.differentiable fun a h => ((r.at' a h).differentiableAt (by simp)).differentiableWithinAt
theorem Regular.continuouslyDifferentiable : ContinuouslyDifferentiable (on D g) :=
  Domains.continuouslyDifferentiable fun a h => ((r.at' a h).of_le le_top).contDiffWithinAt
theorem Regular.smooth : Smooth (on D g) :=
  Domains.smooth fun a h => ((r.at' a h).of_le le_top).contDiffWithinAt
theorem Regular.analytic : Analytic (on D g) :=
  Domains.analytic fun a h => (r.at' a h).analyticAt.analyticWithinAt
end

/-- Whatever values are given to `g` out of `D`, its slope there is the same. -/
theorem not_differentiable {a : S} (h : D a) (n : ¬ DifferentiableWithinAt S g {a | D a} a) :
    ¬ Differentiable (on D g) := fun ⟨f, e, d⟩ => n <| by
  rw [domain_eq] at d
  exact (d a h).congr (fun x hx => (e x _ (value hx)).symm) (e a _ (value h)).symm
theorem not_continuouslyDifferentiable {a : S} (h : D a)
    (n : ¬ DifferentiableWithinAt S g {a | D a} a) : ¬ ContinuouslyDifferentiable (on D g) :=
  fun ⟨f, e, d⟩ => not_differentiable h n ⟨f, e, d.differentiableOn one_ne_zero⟩
theorem not_smooth {a : S} (h : D a) (n : ¬ DifferentiableWithinAt S g {a | D a} a) :
    ¬ Smooth (on D g) := fun ⟨f, e, d⟩ =>
  not_differentiable h n ⟨f, e, d.differentiableOn (by simp)⟩
theorem not_analytic {a : S} (h : D a) (n : ¬ DifferentiableWithinAt S g {a | D a} a) :
    ¬ Analytic (on D g) := fun ⟨f, e, d⟩ => not_differentiable h n ⟨f, e, d.differentiableOn⟩

/-- All of these at once, for all numbers but one. -/
structure RegularExcept (D : S → Prop) (g : S → S) (out : S) : Prop where
  at' (a : S) : D a → a ≠ out → ContDiffAt S ω g a

variable {out : S} (r : RegularExcept D g out)
include r
theorem RegularExcept.differentiable : Except.Differentiable (on D g) out :=
  ⟨g, extends_self, by
    rw [domain_eq]
    exact fun a h n => ((r.at' a h n).differentiableAt (by simp)).differentiableWithinAt⟩
theorem RegularExcept.continuouslyDifferentiable :
    Except.ContinuouslyDifferentiable (on D g) out := ⟨g, extends_self, by
  rw [domain_eq]; exact fun a h n => ((r.at' a h n).of_le le_top).contDiffWithinAt⟩
theorem RegularExcept.smooth : Except.Smooth (on D g) out := ⟨g, extends_self, by
  rw [domain_eq]; exact fun a h n => ((r.at' a h n).of_le le_top).contDiffWithinAt⟩
theorem RegularExcept.analytic : Except.Analytic (on D g) out := ⟨g, extends_self, by
  rw [domain_eq]; exact fun a h n => (r.at' a h n).analyticAt.analyticWithinAt⟩
end

end Odbas.Domains
