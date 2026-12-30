import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Mirror
import Odbas.Octonions

/-! `a \\ b` is `a⁻¹ × b`: what `a` must be multiplied by, on its right, to give `b`. On ℍ, 𝕆 and 𝕊,
the conjugate of a product is that of the conjugates in the other order. So `a \\ b` is the conjugate
of `b* / a*`, and is to / what an image in a mirror is. What has no mirror image is proved here. -/

namespace Odbas.LeftDivision
open Partial

/-- The conjugation, which goes back to where it comes from. -/
def conj (S : Type u) [InvolutiveStar S] : S ≃ S := star_involutive.toPerm
abbrev div {S : Type u} [Mul S] [Inv S] [Zero S] (a b c : S) : Prop := a ≠ 0 ∧ a⁻¹ * b = c

/-! ### On ℍ -/

section
open Quaternion

theorem quaternion (a b c : Quaternion ℝ) :
    div a b c ↔ conj _ a ≠ 0 ∧ conj _ b / conj _ a = conj _ c := by
  show _ ↔ star a ≠ 0 ∧ star b / star a = star c
  have h : star a⁻¹ = (star a)⁻¹ := by
    rw [Quaternion.inv_def, Quaternion.inv_def, star_star, Quaternion.normSq_star,
      Quaternion.star_smul, star_star]
  rw [star_ne_zero, div_eq_mul_inv, ← h, ← star_mul, star_inj]
end

/-! ### On 𝕆 and 𝕊 -/

section
open Hypercomplex
variable {B : Type} [Hypercomplex B]

theorem star_inv (a : Pairs B) : star a⁻¹ = (star a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h
  · rw [star_zero, inv_eq, star_zero, smul_zero, star_zero]
  have h' : star a ≠ 0 := star_ne_zero.mpr h
  have n : normSq (star a) = normSq a := real_injective (A := Pairs B) (by
    rw [← mul_star, star_star, star_mul_eq])
  rw [inv_eq, inv_eq, n, Hypercomplex.star_smul]
theorem pairs (a b c : Pairs B) :
    div a b c ↔ conj _ a ≠ 0 ∧ conj _ b / conj _ a = conj _ c := by
  show _ ↔ star a ≠ 0 ∧ star b / star a = star c
  rw [star_ne_zero, div_eq, ← star_inv, ← star_mul, star_inj]
/-- Between real numbers, `r \\ s` is `s / r`. -/
theorem div_real (r s : ℝ) (c : Pairs B) : div (real r) (real s) c ↔ r ≠ 0 ∧ real (s / r) = c := by
  have st (r : ℝ) : star (real r : Pairs B) = real r := by
    rw [real, Hypercomplex.star_smul, star_one]
  rw [pairs]
  show star (real r) ≠ 0 ∧ star (real s) / star (real r) = star c ↔ _
  rw [st, st, real_zero]
  refine and_congr_right fun h => ?_
  rw [real_div h]
  exact ⟨fun k => star_injective ((st _).trans k), fun k => k ▸ (st _).symm⟩
end

/-! ### What has no image -/

section
variable {S : Type} [Mul S] [Inv S] [Zero S]

theorem no (a c : S) : ¬ div 0 a c := fun h => h.1 rfl
theorem not_regular : ¬ Regular (div : S → _) := fun h => by
  obtain ⟨_, _, h, _⟩ := h 0; exact no _ _ h
theorem not_uniquelyRegular : ¬ UniquelyRegular (div : S → _) := fun h => by
  obtain ⟨_, ⟨⟨_, h, _⟩, _⟩, _⟩ := h 0; exact no _ _ h
theorem no_neutral (e : S) : ¬ Neutral div e := fun h => no _ _ (h 0).1

/-- What is needed of the real numbers among these. -/
structure Reals (real : ℝ → S) : Prop where
  eq (r s : ℝ) : real r = real s ↔ r = s
  zero (r : ℝ) : real r = 0 ↔ r = 0
  div {r : ℝ} (h : r ≠ 0) (s : ℝ) : (real r)⁻¹ * real s = real (s / r)
variable {real : ℝ → S} (R : Reals real)
include R

theorem not_powerAssociative : ¬ PowerAssociative (div : S → _) := fun h => by
  have := h (real 2) 0 1 (real (1 / 2))
  norm_num [LeftDivision.div, R.div, R.eq, R.zero, and_assoc, Power] at this
theorem not_moufang : ¬ Moufang (div : S → _) := fun h => by
  have := h (real 1) (real 2) (real 1) (real 2)
  norm_num [LeftDivision.div, R.div, R.eq, R.zero, and_assoc] at this
theorem not_jordanIdentity : ¬ JordanIdentity (div : S → _) := fun h => by
  have := h (real 2) (real 1) (real 2)
  norm_num [LeftDivision.div, R.div, R.eq, R.zero, and_assoc] at this
end

theorem pairs_reals {B : Type} [Hypercomplex B] : Reals (Hypercomplex.real : ℝ → Pairs B) :=
  ⟨Hypercomplex.real_eq, Hypercomplex.real_eq_zero, fun h s =>
    (((div_real _ s _).mpr ⟨h, rfl⟩).2)⟩
theorem quaternion_reals : Reals (fun r : ℝ => (r : Quaternion ℝ)) :=
  ⟨fun _ _ => Quaternion.coe_injective.eq_iff, fun _ => Quaternion.coe_injective.eq_iff' rfl,
    fun {r} _ s => by
      show (r : Quaternion ℝ)⁻¹ * (s : Quaternion ℝ) = ((s / r : ℝ) : Quaternion ℝ)
      rw [← Quaternion.coe_inv, ← Quaternion.coe_mul, mul_comm, ← div_eq_mul_inv]⟩

end Odbas.LeftDivision
