import Odbas.HypercomplexRoots
import Proofs.unary.complex.exp

/-! The exponential and the logarithm of the quaternions, octonions and sedenions: in each of their
copies of ℂ, those of ℂ. -/

namespace Odbas.Hypercomplex
variable {A : Type*} [Hypercomplex A]

/-- e^(p + v) = eᵖ (cos |v| + sin |v| v / |v|), for a real number p and a v without real part. -/
noncomputable def exp : A → A := extend Complex.exp
/-- The only logarithm whose imaginary part is shorter than π. -/
noncomputable def log : A → A := extend Complex.log

/-- Not a negative real number: ln(−1) could be π i, or π j, or π k… -/
def HasLog (a : A) : Prop := a ≠ 0 ∧ NotNegative a

theorem exp_slice {u : A} (h : u * u = -1) (z : ℂ) : exp (slice u z) = slice u (Complex.exp z) :=
  extend_slice h (Complex.exp_conj z)
theorem slice_zero (u : A) : slice u 0 = 0 := by simp [slice]
theorem slice_ne {u : A} (h : u * u = -1) {z : ℂ} : slice u z ≠ 0 ↔ z ≠ 0 :=
  not_congr ⟨fun e => slice_injective h (e.trans (slice_zero u).symm), fun e => e ▸ slice_zero u⟩

namespace Exp

section
variable (unit : ∃ i : A, i * i = -1)
include unit
theorem part : ∃ i : A, i * i = -1 ∧ UnaryPart.Of (exp : A → A) Complex.exp (slice i) := by
  obtain ⟨i, hi⟩ := unit; exact ⟨i, hi, slice_injective hi, exp_slice hi⟩

theorem hasFixedPoint : Unary.HasFixedPoint (exp : A → A) := by
  obtain ⟨i, _, p⟩ := part unit
  obtain ⟨z, h⟩ := unary.complex.exp.has_fixed_point; exact ⟨slice i z, by rw [p.same, h]⟩
theorem not_constant : ¬ Unary.Constant (exp : A → A) := by
  obtain ⟨_, _, p⟩ := part unit; exact UnaryPart.constant p unary.complex.exp.constant
theorem not_idempotent : ¬ Unary.Idempotent (exp : A → A) := by
  obtain ⟨_, _, p⟩ := part unit; exact UnaryPart.idempotent p unary.complex.exp.idempotent
theorem not_unipotent : ¬ Unary.Unipotent (exp : A → A) := by
  obtain ⟨_, _, p⟩ := part unit; exact UnaryPart.unipotent p unary.complex.exp.unipotent
theorem not_potent : ¬ Unary.Potent (exp : A → A) := by
  obtain ⟨_, _, p⟩ := part unit; exact UnaryPart.potent p unary.complex.exp.potent
theorem not_identity : ¬ Unary.Identity (exp : A → A) := by
  obtain ⟨_, _, p⟩ := part unit; exact UnaryPart.identity p unary.complex.exp.identity
theorem not_even : ¬ Unary.Even (exp : A → A) := by
  obtain ⟨_, _, p⟩ := part unit; exact UnaryPart.even p (slice_neg _) unary.complex.exp.even
theorem not_odd : ¬ Unary.Odd (exp : A → A) := by
  obtain ⟨_, _, p⟩ := part unit; exact UnaryPart.odd p (slice_neg _) unary.complex.exp.odd
theorem not_additive : ¬ Unary.Additive (exp : A → A) := by
  obtain ⟨_, _, p⟩ := part unit; exact UnaryPart.additive p (slice_add _) unary.complex.exp.additive
theorem not_multiplicative : ¬ Unary.Multiplicative (exp : A → A) := by
  obtain ⟨_, h, p⟩ := part unit
  exact UnaryPart.multiplicative p (slice_mul h) unary.complex.exp.multiplicative
theorem turn : ∃ q : A, q ≠ 0 ∧ exp q = 1 ∧ exp (0 : A) = 1 := by
  obtain ⟨i, hi⟩ := unit
  refine ⟨slice i (2 * Real.pi * Complex.I), (slice_ne hi).mpr Complex.two_pi_I_ne_zero, ?_, ?_⟩
  · rw [exp_slice hi, Complex.exp_two_pi_mul_I, slice_one]
  · rw [← slice_zero i, exp_slice hi, Complex.exp_zero, slice_one]
theorem not_injective : ¬ Unary.Injective (exp : A → A) := fun h => by
  obtain ⟨q, n, e, z⟩ := turn unit; exact h q 0 n (e.trans z.symm)
theorem ne_zero (a : A) : exp a ≠ 0 := by
  obtain ⟨i, hi⟩ := unit
  obtain ⟨u, z, h, _, rfl⟩ := in_slice hi a
  rw [exp_slice h]; exact (slice_ne h).mpr (Complex.exp_ne_zero z)
theorem not_surjective : ¬ Unary.Surjective (exp : A → A) := fun h => by
  obtain ⟨x, h⟩ := h 0; exact ne_zero unit x h
theorem surjective_except : Unary.Except.Surjective (exp : A → A) 0 := fun a n => by
  obtain ⟨i, hi⟩ := unit
  obtain ⟨u, z, h, _, rfl⟩ := in_slice hi a
  exact ⟨slice u (Complex.log z), by rw [exp_slice h, Complex.exp_log ((slice_ne h).mp n)]⟩
end

/-- What has the exponential w is in the same copy of ℂ as w. -/
theorem same_slice {w b : A} (hw : w * w = -1) (h : exp b = w) : ∃ z, slice w z = b := by
  obtain ⟨u, z, hu, _, rfl⟩ := in_slice hw b
  rw [exp_slice hu] at h
  generalize Complex.exp z = s at h
  have t := congrArg trace h
  have tw : trace w = 0 := by
    have : w = slice w Complex.I := by simp [slice]
    rw [this, trace_slice hw]; simp
  have re : s.re = 0 := by rw [trace_slice hu, tw] at t; linarith
  rw [slice, re, zero_smul, zero_add] at h
  have im : s.im ≠ 0 := fun e => not_real hw 0 (by rw [← h, e, zero_smul, zero_smul])
  refine ⟨⟨z.re, z.im * s.im⁻¹⟩, ?_⟩
  rw [← h]; simp only [slice, smul_smul, mul_assoc, inv_mul_cancel₀ im, mul_one]

/-- On ℂ, 2πi is a period. There would be one here too if all the copies of ℂ had the same i: a period
must be in each of them, and so it is a real number. -/
theorem not_periodic {i j : A} (hi : i * i = -1) (hj : j * j = -1) (n : ∀ z, slice i z ≠ j) :
    ¬ Unary.Periodic (exp : A → A) := fun ⟨p, p0, h⟩ => p0 <| by
  have all {w : A} (hw : w * w = -1) : ∃ z, slice w z = p := by
    have e : exp (slice w ((Real.pi / 2 : ℝ) * Complex.I)) = w := by
      rw [exp_slice hw, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]; simp [slice]
    obtain ⟨z, hz⟩ := same_slice hw ((h _).trans e)
    exact ⟨z - (Real.pi / 2 : ℝ) * Complex.I, by rw [sub_eq_add_neg, slice_add, slice_neg, hz]; abel⟩
  obtain ⟨z, rfl⟩ := all hi
  obtain ⟨w, e⟩ := all hj
  have im : w.im = 0 := by
    by_contra m
    refine n ⟨w.im⁻¹ * (z.re - w.re), w.im⁻¹ * z.im⟩ ?_
    have : w.im • j = (z.re - w.re) • 1 + z.im • i := by
      rw [sub_smul, sub_add_eq_add_sub, eq_sub_iff_add_eq, add_comm]; exact e
    rw [show j = w.im⁻¹ • w.im • j by rw [smul_smul, inv_mul_cancel₀ m, one_smul], this]
    simp only [slice, smul_add, smul_smul]
  have real : w = (w.re : ℂ) := Complex.ext rfl im
  have one := h 0
  rw [zero_add, ← slice_zero j, ← e, exp_slice hj, exp_slice hj, Complex.exp_zero] at one
  have one := slice_injective hj one
  rw [real, ← Complex.ofReal_exp, Complex.ofReal_eq_one, Real.exp_eq_one_iff] at one
  rw [← e, real, one, Complex.ofReal_zero, slice_zero]

end Exp

namespace Log
open Domains PartialUnary
variable (unit : ∃ i : A, i * i = -1)
include unit

theorem in_slice' {a : A} (h : HasLog a) :
    ∃ u z, u * u = -1 ∧ slice u z = a ∧ z ≠ 0 ∧ log a = slice u (Complex.log z) := by
  obtain ⟨i, hi⟩ := unit
  obtain ⟨u, z, hu, _, rfl⟩ := in_slice hi a
  refine ⟨u, z, hu, rfl, (slice_ne hu).mp h.1, extend_slice hu (Complex.log_conj z fun e => ?_)⟩
  rw [Complex.arg_eq_pi_iff] at e
  exact h.2 z.re e.1 (by rw [slice, e.2, zero_smul, add_zero])
theorem back {a : A} (h : HasLog a) : exp (log a) = a := by
  obtain ⟨u, z, hu, rfl, n, e⟩ := in_slice' unit h
  rw [e, exp_slice hu, Complex.exp_log n]
theorem injective : Injective (on HasLog (log : A → A)) := fun a b x ⟨h, e⟩ ⟨k, i⟩ => by
  rw [← back unit h, e, ← i, back unit k]
omit unit in
theorem no : ¬ HasLog (0 : A) := fun h => h.1 rfl
omit unit in
theorem minus : ¬ HasLog (-1 : A) := fun h => Roots.no h.2
theorem real (r : ℝ) : on HasLog (log : A → A) (Real.exp r • 1) (r • 1) := by
  obtain ⟨i, hi⟩ := unit
  have p := Real.exp_pos r
  have d : HasLog (Real.exp r • (1 : A)) := by
    refine ⟨fun e => p.ne' (real_injective (A := A) (by rw [e, zero_smul])), fun s hs e => ?_⟩
    linarith [real_injective e]
  refine ⟨d, ?_⟩
  rw [← slice_real i, ← slice_real i, log, extend_slice hi, ← Complex.ofReal_log p.le, Real.log_exp]
  rw [Complex.conj_ofReal, ← Complex.ofReal_log p.le, Complex.conj_ofReal]
theorem one : on HasLog (log : A → A) 1 0 := by simpa using real unit 0
theorem e : on HasLog (log : A → A) (Real.exp 1 • 1) 1 := by simpa using real unit 1
theorem hasFixedPoint : HasFixedPoint (on HasLog (log : A → A)) := by
  obtain ⟨i, hi⟩ := unit
  obtain ⟨z, n, e⟩ := unary.complex.ln.has_fixed_point
  have real (r : ℝ) (h : z = r) : False := by
    have := Complex.exp_log n
    rw [e, h, ← Complex.ofReal_exp, Complex.ofReal_inj] at this
    linarith [Real.add_one_le_exp r]
  have im : z.im ≠ 0 := fun h => real z.re (Complex.ext rfl h)
  refine ⟨slice i z, ⟨(slice_ne hi).mpr n, fun r _ h => ?_⟩, ?_⟩
  · rw [← slice_real i] at h; exact real r (slice_injective hi h)
  · rw [log, extend_slice hi (Complex.log_conj z fun h => im (Complex.arg_eq_pi_iff.mp h).2), e]
theorem not_antiIdentity : ¬ AntiIdentity (on HasLog (log : A → A)) := fun h => by
  obtain ⟨x, k⟩ := hasFixedPoint unit; exact h x k
theorem one_ne : (1 : A) ≠ 0 := fun h => one_ne_zero (real_injective (A := A) (by rw [one_smul, zero_smul, h]))
theorem not_constant : ¬ Constant (on HasLog (log : A → A)) :=
  Domains.not_constant (one unit) (b := 0) fun h => no h.1
theorem not_idempotent : ¬ Idempotent (on HasLog (log : A → A)) :=
  Domains.not_idempotent (one unit) fun h => no h.1
theorem not_unipotent : ¬ Unipotent (on HasLog (log : A → A)) := Domains.not_unipotent (e unit) (one unit) no
theorem not_potent : ¬ Potent (on HasLog (log : A → A)) := Domains.not_potent (one unit) no
theorem not_even : ¬ Even (on HasLog (log : A → A)) := Domains.not_even (one unit) fun h => minus h.1
theorem not_odd : ¬ Odd (on HasLog (log : A → A)) := Domains.not_odd (one unit) fun h => minus h.1
theorem not_periodic : ¬ Periodic (on HasLog (log : A → A)) := Domains.not_periodic (injective unit) (one unit)
theorem not_multiplicative : ¬ Multiplicative (on HasLog (log : A → A)) :=
  Domains.not_multiplicative (one unit) (e unit) fun h => one_ne unit (by
    rw [one_mul, zero_mul] at h; exact (e unit).2.symm.trans h.2)
theorem not_additive : ¬ Additive (on HasLog (log : A → A)) :=
  Domains.not_additive (one unit) (one unit) fun h => by
    have b := back unit h.1
    rw [h.2, add_zero, ← (one unit).2, back unit (one unit).1] at b
    exact one_ne unit (left_eq_add.mp b)
/-- 2πi is too long: its exponential is 1, and the logarithm of 1 is 0. -/
theorem not_surjective : ¬ Surjective (on HasLog (log : A → A)) := fun h => by
  obtain ⟨q, n, e, _⟩ := Exp.turn unit
  obtain ⟨x, h⟩ := h q
  have b := back unit h.1
  rw [h.2, e] at b
  rw [← b] at h; exact n (h.2.symm.trans (one unit).2)

end Log
end Odbas.Hypercomplex
