import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Rat
import Odbas.Analysis

/-! √a and ³√a among whole or rational numbers, where they are only defined for some a: the b such
that `b ^ n = a`. `P` says which b can be results: for √, those that are not negative. -/

namespace Odbas.ExactRoots
open PartialUnary

/-- fⁿ(a), from 2 on, starts with f(f(a)). -/
theorem two_steps {S : Type*} {f : S → S → Prop} {a v : S} :
    ∀ {n : ℕ}, Power f a (n + 2) v → ∃ x y, f a x ∧ f x y
  | 0, ⟨x, ⟨_, rfl, h⟩, k⟩ => ⟨x, v, h, k⟩
  | n + 1, ⟨_, h, _⟩ => two_steps (n := n) h

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]

structure Roots (f : R → R → Prop) (P : R → Prop) (n : ℕ) : Prop where
  iff (a b : R) : f a b ↔ P b ∧ b ^ n = a
  mono : StrictMonoOn (· ^ n) {b | P b}
  two_le : 2 ≤ n
  one : P 1
  two : P 2
  mul {a b : R} : P a → P b → P (a * b)

section
variable {f : R → R → Prop} {P : R → Prop} {n : ℕ} (r : Roots f P n)
include r

theorem at_one : f 1 1 := (r.iff _ _).mpr ⟨r.one, one_pow n⟩
theorem at_two : f (2 ^ n) 2 := (r.iff _ _).mpr ⟨r.two, rfl⟩
theorem wellDefined : WellDefined f := by
  rintro a _ x y rfl h k
  have h := (r.iff _ _).mp h; have k := (r.iff _ _).mp k
  exact r.mono.injOn h.1 k.1 (h.2.trans k.2.symm)
theorem injective : Injective f := fun a b x h k =>
  ((r.iff _ _).mp h).2.symm.trans ((r.iff _ _).mp k).2
theorem hasFixedPoint : HasFixedPoint f := ⟨1, at_one r⟩
theorem strictlyIncreasing : StrictlyIncreasing f := fun a b x y h k l => by
  have h := (r.iff _ _).mp h; have k := (r.iff _ _).mp k
  exact (r.mono.lt_iff_lt h.1 k.1).mp (by simp only [h.2, k.2]; exact l)
theorem increasing : Increasing f := fun a b x y h k l => by
  have h := (r.iff _ _).mp h; have k := (r.iff _ _).mp k
  exact (r.mono.le_iff_le h.1 k.1).mp (by simp only [h.2, k.2]; exact l)
theorem multiplicative : Multiplicative f := fun a b x y h k => by
  have h := (r.iff _ _).mp h; have k := (r.iff _ _).mp k
  exact (r.iff _ _).mpr ⟨r.mul h.1 k.1, by rw [mul_pow, h.2, k.2]⟩
theorem one_lt : (1 : R) < 2 ^ n := one_lt_pow₀ one_lt_two (by have := r.two_le; omega)
theorem not_two : ¬ f 2 2 := fun h => by
  have := ((r.iff _ _).mp h).2
  have l : (2 : R) ^ 1 < 2 ^ n := pow_lt_pow_right₀ one_lt_two r.two_le
  rw [pow_one, this] at l; exact l.false
theorem not_identity : ¬ Identity f := fun h => not_two r (h 2)
theorem not_antiIdentity : ¬ AntiIdentity f := fun h => h 1 (at_one r)
theorem not_constant : ¬ Constant f := fun h => by
  have := ((r.iff _ _).mp ((h 1 (2 ^ n) 1).mp (at_one r))).2
  rw [one_pow] at this; exact (one_lt r).ne this
theorem not_decreasing : ¬ Decreasing f := fun h =>
  (h _ _ _ _ (at_one r) (at_two r) (one_lt r).le).not_gt one_lt_two
theorem not_strictlyDecreasing : ¬ StrictlyDecreasing f := fun h =>
  (h _ _ _ _ (at_one r) (at_two r) (one_lt r)).not_gt one_lt_two

section
/-! 2 has no root. -/
variable (no : ∀ b, ¬ f 2 b)
include no
theorem not_closed : ¬ Closed f := fun h => (h 2).elim no
theorem not_involutive : ¬ Involutive f := fun h => (h 2).elim fun x k => no x k.1
theorem not_idempotent : ¬ Idempotent f := fun h => by
  obtain ⟨x, k, l⟩ := (h (2 ^ n) 2).mpr (at_two r)
  obtain rfl := wellDefined r _ _ _ _ rfl k (at_two r); exact no _ l
theorem not_unipotent : ¬ Unipotent f := fun h => by
  obtain ⟨x, k, _⟩ := (h 1 2 1).mp ⟨1, at_one r, at_one r⟩; exact no x k
theorem not_potent : ¬ Potent f := fun h => by
  obtain ⟨m, h⟩ := h (2 ^ n)
  obtain ⟨x, y, k, l⟩ := two_steps ((h 2).mpr (at_two r))
  obtain rfl := wellDefined r _ _ _ _ rfl k (at_two r); exact no _ l
theorem not_additive : ¬ Additive f := fun h => no 2 (by
  have := h 1 1 1 1 (at_one r) (at_one r); rwa [one_add_one_eq_two] at this)
theorem not_subadditive : ¬ Subadditive f := fun h => by
  obtain ⟨v, k, _⟩ := h 1 1 1 1 (at_one r) (at_one r); rw [one_add_one_eq_two] at k; exact no v k
end
omit r in
/-- Among ℚ, 2 is between 1 and 2ⁿ. -/
theorem not_convex {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {f : K → K → Prop}
    {P : K → Prop} (r : Roots f P n) (no : ∀ b, ¬ f 2 b) : ¬ Convex f := fun h => by
  have l := one_lt r
  have p : (0 : K) < 2 ^ n - 1 := by linarith
  obtain ⟨v, k, _⟩ := h (2 ^ n) 1 (1 / (2 ^ n - 1)) _ _ (at_two r) (at_one r)
    ⟨by positivity, by rw [div_le_one p]; linarith [pow_le_pow_right₀ one_le_two r.two_le (a := (2 : K))]⟩
  rw [show 1 / (2 ^ n - 1) * 2 ^ n + (1 - 1 / (2 ^ n - 1)) * 1 = (2 : K) by field_simp; ring] at k
  exact no v k

omit r in
theorem not_periodic {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {f : K → K → Prop}
    {P : K → Prop} (r : Roots f P n) : ¬ Periodic f := fun ⟨p, p0, h⟩ => p0 <| by
  have := injective r _ _ _ (at_one r) ((h 1 1).mp (at_one r))
  linarith

end

/-- Everything is continuous on whole numbers, as they are far from each other. -/
theorem continuous_of_discrete {S : Type*} [Zero S] [TopologicalSpace S] [DiscreteTopology S]
    {f : S → S → Prop} (w : WellDefined f) : PartialUnary.Continuous f := by
  classical
  refine ⟨fun a => if h : ∃ x, f a x then h.choose else 0, fun a x h => ?_,
    continuous_of_discreteTopology.continuousOn⟩
  show (if h : ∃ x, f a x then h.choose else 0) = x
  rw [dite_eq_left ⟨x, h⟩]; exact w _ _ _ _ rfl (⟨x, h⟩ : ∃ x, f a x).choose_spec h

/-- A function on ℚ that has the same values as a continuous one on ℝ. -/
theorem continuous_of_real {f : ℚ → ℚ → Prop} {g : ℝ → ℝ} (h : ∀ a x, f a x → g a = x)
    (c : ∀ a x, f a x → ContinuousAt g a) : PartialUnary.Continuous f := by
  classical
  have e (a x : ℚ) (k : f a x) : (if h : ∃ x, f a x then h.choose else 0) = x := by
    rw [dite_eq_left ⟨x, k⟩]
    exact_mod_cast (h a _ (⟨x, k⟩ : ∃ x, f a x).choose_spec).symm.trans (h a x k)
  refine ⟨fun a => if h : ∃ x, f a x then h.choose else 0, e, ?_⟩
  rw [Rat.isEmbedding_coe_real.continuousOn_iff]
  have : ContinuousOn (fun a : ℚ => g a) (domain f) := fun a ⟨x, k⟩ =>
    ((c a x k).comp Rat.continuous_coe_real.continuousAt).continuousWithinAt
  exact this.congr fun a ⟨x, k⟩ => by
    show ((if h : ∃ x, f a x then h.choose else 0 : ℚ) : ℝ) = _
    rw [e a x k]; exact (h a x k).symm

/-! ### 2 is not a square, a cube nor a fourth power -/

theorem square_int (b : ℤ) : b ^ 2 ≠ 2 := fun h => by
  have : b < 2 := by nlinarith
  have : -2 < b := by nlinarith
  interval_cases b <;> omega
theorem cube_int (b : ℤ) : b ^ 3 ≠ 2 := fun h => by
  have : b < 2 := by nlinarith [sq_nonneg b, sq_nonneg (b + 1)]
  have : 0 < b := by nlinarith [sq_nonneg b]
  interval_cases b; omega
theorem fourth_int (b : ℤ) : b ^ 4 ≠ 2 := fun h =>
  square_int (b ^ 2) (by rw [← h]; ring)
/-- The root of a whole number is whole, or is not rational. -/
theorem whole {n : ℕ} (n0 : 0 < n) (no : ∀ b : ℤ, b ^ n ≠ 2) (b : ℚ) : b ^ n ≠ 2 := fun h => by
  by_cases k : ∃ y : ℤ, (b : ℝ) = y
  · obtain ⟨y, k⟩ := k
    have k : b = y := by exact_mod_cast k
    exact no y (by rw [k] at h; exact_mod_cast h)
  · exact irrational_nrt_of_notint_nrt n 2 (x := (b : ℝ)) (by exact_mod_cast h) k n0 ⟨b, rfl⟩

end Odbas.ExactRoots
