import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Odbas.ComplexRoots
import Odbas.Octonions
import Odbas.UnaryPart

/-! ℍ, 𝕆 and 𝕊 are made of copies of ℂ, that only have the real numbers in common: one for each number
`u` such that `u² = −1`, and for its opposite. So their numbers have powers and roots like those of ℂ. -/

namespace Odbas.Hypercomplex
variable {A : Type*} [Hypercomplex A]

/-- The number `a + b u`, for `a + b i`. -/
def slice (u : A) (z : ℂ) : A := z.re • 1 + z.im • u

theorem slice_one (u : A) : slice u 1 = 1 := by simp [slice]
theorem slice_real (u : A) (r : ℝ) : slice u r = r • 1 := by simp [slice]
theorem slice_neg (u : A) (z : ℂ) : slice u (-z) = -slice u z := by
  simp only [slice, Complex.neg_re, Complex.neg_im, neg_smul]; abel
theorem slice_add (u : A) (z w : ℂ) : slice u (z + w) = slice u z + slice u w := by
  simp only [slice, Complex.add_re, Complex.add_im, add_smul]; abel

section
variable {u : A} (h : u * u = -1)
include h
theorem slice_mul (z w : ℂ) : slice u (z * w) = slice u z * slice u w := by
  simp only [slice, Complex.mul_re, Complex.mul_im, add_mul, mul_add, scale_left, scale_right, one_mul,
    mul_one, h]
  module
theorem not_real (r : ℝ) : u ≠ r • 1 := fun e => by
  have : (r * r) • (1 : A) = (-1 : ℝ) • 1 := by
    rw [e, scale_left, one_mul, smul_smul] at h; rw [h, neg_one_smul]
  nlinarith [real_injective this, mul_self_nonneg r]
theorem slice_injective {z w : ℂ} (e : slice u z = slice u w) : z = w := by
  have im : z.im = w.im := by
    by_contra n
    refine not_real h ((z.im - w.im)⁻¹ * (w.re - z.re)) ?_
    have : (z.im - w.im) • u = (w.re - z.re) • (1 : A) := by
      rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, add_comm (w.re • (1 : A)), add_comm]
      simpa only [slice, add_comm] using e
    rw [SemigroupAction.mul_smul, ← this, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr n), one_smul]
  refine Complex.ext (real_injective (A := A) ?_) im
  simpa only [slice, im, add_left_inj] using e
theorem star_unit : star u = -u := by
  have t : trace u = 0 := by
    by_contra n
    refine not_real h ((trace u)⁻¹ * (normSq u - 1)) ?_
    have : trace u • u = (normSq u - 1) • (1 : A) := by
      have s := square u
      rw [h, eq_sub_iff_add_eq] at s
      rw [sub_smul, one_smul, ← s]; abel
    rw [SemigroupAction.mul_smul, ← this, smul_smul, inv_mul_cancel₀ n, one_smul]
  rw [star_eq, t, zero_smul, zero_sub]
theorem trace_slice (z : ℂ) : trace (slice u z) = 2 * z.re := by
  refine real_injective (A := A) ?_
  have e : star (slice u z) = z.re • 1 - z.im • u := by
    simp only [slice, star_add, star_smul, star_one, star_unit h, smul_neg]; abel
  have := star_eq (slice u z)
  rw [e, eq_sub_iff_add_eq] at this
  rw [← this, slice]; module
theorem normSq_im (y : ℝ) : normSq (y • u) = y * y := by
  refine real_injective (A := A) ?_
  rw [← mul_star, star_smul, star_unit h, scale_left, scale_right, mul_neg, h, neg_neg, smul_smul]
end

/-- Each number is in one of the copies of ℂ, where its imaginary part is not negative. `i` is only
there for the real numbers, that are in all of them. -/
theorem in_slice {i : A} (hi : i * i = -1) (a : A) : ∃ u z, u * u = -1 ∧ 0 ≤ z.im ∧ slice u z = a := by
  let p := trace a / 2
  let v := a - p • 1
  have sv : star v = -v := by
    simp only [v, star_sub, star_smul, star_one, star_eq a, p]; module
  have vv : v * v = -(normSq v • 1) := by rw [← mul_star, sv, mul_neg, neg_neg]
  by_cases v0 : v = 0
  · exact ⟨i, p, hi, le_rfl, by rw [slice_real]; exact (sub_eq_zero.mp v0).symm⟩
  · have n : 0 < normSq v := lt_of_le_of_ne (normSq_nonneg v) (normSq_ne v0).symm
    have s := Real.sqrt_pos.mpr n
    refine ⟨(√(normSq v))⁻¹ • v, ⟨p, √(normSq v)⟩, ?_, s.le, ?_⟩
    · rw [scale_left, scale_right, vv, smul_neg, smul_neg, smul_smul, smul_smul, ← mul_inv_rev]
      rw [Real.mul_self_sqrt n.le, inv_mul_cancel₀ n.ne', one_smul]
    · simp only [slice, smul_smul, mul_inv_cancel₀ s.ne', one_smul, v]; abel

/-! ### Powers -/

/-- `f` is aⁿ, as it is in each of the copies of ℂ. -/
structure Power (f : A → A) (n : ℕ) : Prop where
  unit : ∃ i : A, i * i = -1
  same {u : A} (h : u * u = -1) (z : ℂ) : f (slice u z) = slice u (z ^ n)
  ne : n ≠ 0

namespace Power
variable {f : A → A} {n : ℕ} (p : Power f n)
include p
theorem part : ∃ i : A, UnaryPart.Of f (fun z : ℂ => z ^ n) (slice i) := by
  obtain ⟨i, hi⟩ := p.unit
  exact ⟨i, slice_injective hi, p.same hi⟩
theorem even (e : _root_.Even n) : Unary.Even f := fun a => by
  obtain ⟨i, hi⟩ := p.unit
  obtain ⟨u, z, h, _, rfl⟩ := in_slice hi a
  rw [← slice_neg, p.same h, p.same h, e.neg_pow]
theorem odd (e : _root_.Odd n) : Unary.Odd f := fun a => by
  obtain ⟨i, hi⟩ := p.unit
  obtain ⟨u, z, h, _, rfl⟩ := in_slice hi a
  rw [← slice_neg, p.same h, p.same h, e.neg_pow, slice_neg]
theorem surjective : Unary.Surjective f := fun a => by
  obtain ⟨i, hi⟩ := p.unit
  obtain ⟨u, z, h, _, rfl⟩ := in_slice hi a
  exact ⟨slice u (z ^ (1 / n : ℂ)), by rw [p.same h, ComplexRoots.root_pow p.ne]⟩
theorem not_periodic : ¬ Unary.Periodic f := fun ⟨q, q0, h⟩ => q0 <| by
  obtain ⟨i, hi⟩ := p.unit
  obtain ⟨u, z, hu, _, rfl⟩ := in_slice hi q
  have h := h 0
  have zero : slice u 0 = 0 := by simp [slice]
  rw [zero_add, ← zero, p.same hu, p.same hu] at h
  have := slice_injective hu h
  rw [zero_pow p.ne, pow_eq_zero_iff p.ne] at this
  rw [this, zero]
theorem not_additive : ¬ Unary.Additive (fun z : ℂ => z ^ n) → ¬ Unary.Additive f :=
  p.part.elim fun _ q => UnaryPart.additive q (slice_add _)
theorem not_even : ¬ Unary.Even (fun z : ℂ => z ^ n) → ¬ Unary.Even f :=
  p.part.elim fun _ q => UnaryPart.even q (slice_neg _)
theorem not_odd : ¬ Unary.Odd (fun z : ℂ => z ^ n) → ¬ Unary.Odd f :=
  p.part.elim fun _ q => UnaryPart.odd q (slice_neg _)
end Power

/-- What two numbers do is also done by the pairs that they make with 0. -/
theorem not_multiplicative_up {f : A → A} {g : Pairs A → Pairs A} (h : ∀ a, g (up a) = up (f a)) :
    ¬ Unary.Multiplicative f → ¬ Unary.Multiplicative g := mt fun m a b => (up_eq _ _).mp <| by
  rw [← h, ← up_mul, m, h, h, up_mul]

/-- a², a³ and a⁴. For more than two factors, × is associative as long as they are all the same. -/
def second (a : A) : A := a * a
def third (a : A) : A := a * a * a
def fourth (a : A) : A := a * a * a * a

section
variable (i : ∃ i : A, i * i = -1)
include i
theorem second_power : Power (second : A → A) 2 :=
  ⟨i, fun h z => by simp only [second, pow_succ, pow_zero, one_mul, slice_mul h], by decide⟩
theorem third_power : Power (third : A → A) 3 :=
  ⟨i, fun h z => by simp only [third, pow_succ, pow_zero, one_mul, slice_mul h], by decide⟩
theorem fourth_power : Power (fourth : A → A) 4 :=
  ⟨i, fun h z => by simp only [fourth, pow_succ, pow_zero, one_mul, slice_mul h], by decide⟩
end
theorem second_up (a : A) : second (up a) = up (second a) := by simp only [second, up_mul]
theorem third_up (a : A) : third (up a) = up (third a) := by simp only [third, up_mul]
theorem fourth_up (a : A) : fourth (up a) = up (fourth a) := by simp only [fourth, up_mul]

/-! ### Functions on ℂ -/

/-- A function on ℂ, extended to more dimensions. With a = p + v, where p is a real number and v has no
real part, it is the function of p + |v| i, with v / |v| in the place of i. -/
noncomputable def extend (g : ℂ → ℂ) (a : A) : A :=
  let p := trace a / 2
  let v := a - p • 1
  let w := g ⟨p, √(normSq v)⟩
  w.re • 1 + (w.im / √(normSq v)) • v

open ComplexConjugate in
/-- u and −u are for the same copy of ℂ, where i and −i are swapped. So `g` must not see the difference. -/
theorem extend_slice {g : ℂ → ℂ} {u : A} (h : u * u = -1) {z : ℂ} (c : g (conj z) = conj (g z)) :
    extend g (slice u z) = slice u (g z) := by
  have up {u : A} (h : u * u = -1) {z : ℂ} (c : g (conj z) = conj (g z)) (im : 0 ≤ z.im) :
      extend g (slice u z) = slice u (g z) := by
    have t : trace (slice u z) / 2 = z.re := by rw [trace_slice h]; ring
    have v : slice u z - z.re • 1 = z.im • u := by rw [slice]; abel
    simp only [extend, t, v, normSq_im h, Real.sqrt_mul_self im]
    show (g z).re • (1 : A) + ((g z).im / z.im) • z.im • u = _
    rcases im.eq_or_lt with e | l
    · have i := congrArg Complex.im c
      rw [show conj z = z from Complex.ext rfl (by rw [Complex.conj_im, ← e, neg_zero]), Complex.conj_im] at i
      rw [slice, ← e, zero_smul, smul_zero, show (g z).im = 0 by linarith, zero_smul]
    · rw [slice, smul_smul, div_mul_cancel₀ _ l.ne']
  have flip (z : ℂ) : slice u z = slice (-u) (conj z) := by
    simp only [slice, Complex.conj_re, Complex.conj_im, smul_neg, neg_smul, neg_neg]
  rcases le_total 0 z.im with im | im
  · exact up h c im
  · rw [flip, up (by rw [neg_mul_neg, h]) (by rw [Complex.conj_conj, c, Complex.conj_conj])
      (by rw [Complex.conj_im]; linarith), c, ← flip]

/-! ### Roots -/

/-- The n-th root of a that is the nearest to the positive numbers. -/
noncomputable def root (n : ℕ) : A → A := extend fun z => z ^ (1 / n : ℂ)

/-- Not a negative real number: for these there is no nearest root, as −1 has the roots i, j, k… -/
def NotNegative (a : A) : Prop := ∀ r : ℝ, r < 0 → a ≠ r • 1

theorem root_slice {u : A} (h : u * u = -1) {n : ℕ} (n0 : n ≠ 0) {z : ℂ} (im : 0 ≤ z.im)
    (re : z.im = 0 → 0 ≤ z.re) : root n (slice u z) = slice u (z ^ (1 / n : ℂ)) := by
  have t : trace (slice u z) / 2 = z.re := by rw [trace_slice h]; ring
  have v : slice u z - z.re • 1 = z.im • u := by rw [slice]; abel
  simp only [root, extend, t, v, normSq_im h, Real.sqrt_mul_self im]
  show (z ^ (1 / n : ℂ)).re • (1 : A) + ((z ^ (1 / n : ℂ)).im / z.im) • z.im • u = _
  rcases im.eq_or_lt with e | l
  · have r : z = ((z.re ^ (1 / n : ℝ) : ℝ) ^ n : ℝ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re, one_div, Real.rpow_inv_natCast_pow (re e.symm) n0]
      · rw [Complex.ofReal_im, e]
    have : z ^ (1 / n : ℂ) = (z.re ^ (1 / n : ℝ) : ℝ) := by
      conv_lhs => rw [r]
      exact ComplexRoots.root_real n0 (Real.rpow_nonneg (re e.symm) _)
    rw [this, slice_real, Complex.ofReal_re, Complex.ofReal_im]; simp
  · rw [slice, smul_smul, div_mul_cancel₀ _ l.ne']
theorem root_real {i : A} (hi : i * i = -1) {n : ℕ} (n0 : n ≠ 0) {r : ℝ} (h : 0 ≤ r) :
    root n ((r ^ n) • (1 : A)) = r • 1 := by
  have := root_slice hi n0 (z := ((r ^ n : ℝ) : ℂ)) (by rw [Complex.ofReal_im]) (fun _ => by rw [Complex.ofReal_re]; positivity)
  rwa [slice_real, ComplexRoots.root_real n0 h, slice_real] at this

end Odbas.Hypercomplex
