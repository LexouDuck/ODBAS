import Mathlib.Tactic.LinearCombination
import Odbas.Octonions

/-! The octonions whose size is 1: a sphere, on which × is not associative. -/

namespace Odbas
open Hypercomplex

namespace Octonion
set_option maxHeartbeats 4000000 in
/-- The product of two sums of 8 squares is a sum of 8 squares. -/
theorem normSq_mul (a b : Octonion) : normSq (a * b) = normSq a * normSq b := by
  show Quaternion.normSq _ + Quaternion.normSq _ =
    (Quaternion.normSq _ + Quaternion.normSq _) * (Quaternion.normSq _ + Quaternion.normSq _)
  simp [Quaternion.normSq_def', Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring
end Octonion

/-- The octonions whose size is 1. -/
def UnitOctonion : Type := {a : Octonion // normSq a = 1}

namespace UnitOctonion

noncomputable instance : Mul UnitOctonion := ⟨fun a b => ⟨a.1 * b.1, by rw [Octonion.normSq_mul, a.2, b.2, one_mul]⟩⟩
noncomputable instance : One UnitOctonion := ⟨⟨1, by
  show Quaternion.normSq _ + Quaternion.normSq _ = (1 : ℝ); norm_num [Quaternion.normSq_def']⟩⟩

theorem ext {a b : UnitOctonion} : a.1 = b.1 → a = b := Subtype.ext
theorem ne {a b : UnitOctonion} (h : a.1 ≠ b.1) : a ≠ b := fun k => h (congrArg Subtype.val k)
theorem ne_zero (a : UnitOctonion) : a.1 ≠ 0 := fun h => by
  have : normSq (0 : Octonion) = 0 := by
    show Quaternion.normSq _ + Quaternion.normSq _ = (0 : ℝ); norm_num [Quaternion.normSq_def']
  exact zero_ne_one (this.symm.trans (h ▸ a.2))
theorem mul_val (a b : UnitOctonion) : (a * b).1 = a.1 * b.1 := rfl
theorem one_val : (1 : UnitOctonion).1 = 1 := rfl

noncomputable def inv (a : UnitOctonion) : UnitOctonion := ⟨a.1⁻¹, by
  have := Octonion.normSq_mul a.1 a.1⁻¹
  rw [mul_inv a.ne_zero, a.2, one_mul] at this
  exact this.symm.trans (1 : UnitOctonion).2⟩
theorem mul_inv (a : UnitOctonion) : a * a.inv = 1 := ext (Hypercomplex.mul_inv a.ne_zero)
theorem inv_mul (a : UnitOctonion) : a.inv * a = 1 := ext (Hypercomplex.inv_mul a.ne_zero)
theorem neutral : Binary.Neutral ((· * ·) : UnitOctonion → UnitOctonion → UnitOctonion) 1 :=
  fun a => ⟨ext (mul_one a.1), ext (one_mul a.1)⟩

/-- For numbers whose size is 1. -/
local macro "size" : tactic => `(tactic| (
  show Quaternion.normSq _ + Quaternion.normSq _ = (1 : ℝ)
  norm_num [Quaternion.normSq_def', Octonion.i, Octonion.j, Octonion.l]))
def i : UnitOctonion := ⟨Octonion.i, by size⟩
def j : UnitOctonion := ⟨Octonion.j, by size⟩
def l : UnitOctonion := ⟨Octonion.l, by size⟩
/-- −1 -/
noncomputable def opposite : UnitOctonion := ⟨-1, by
  show Quaternion.normSq _ + Quaternion.normSq _ = (1 : ℝ); norm_num [Quaternion.normSq_def']⟩
theorem opposite_ne : opposite ≠ 1 := ne fun h => by
  have := congrArg (·.1.re) h; norm_num [opposite, one_val] at this
theorem i_one : i ≠ 1 := ne fun h => by
  have := congrArg (·.1.re) h; norm_num [i, Octonion.i, one_val] at this
theorem ii_one : i * i ≠ 1 := ne fun h => by
  rw [mul_val] at h
  have := congrArg (·.1.re) h; norm_num [i, Octonion.i, one_val] at this
theorem ii_i : i * i ≠ i := ne fun h => by
  rw [mul_val] at h
  have := congrArg (·.1.re) h; norm_num [i, Octonion.i] at this

/-- (3 + 4i) / 5 -/
noncomputable def tilt : UnitOctonion := ⟨⟨⟨3 / 5, 4 / 5, 0, 0⟩, 0⟩, by size⟩
/-- Its powers, written with the denominator 5ⁿ⁺¹, have numerators that are 3 and 4 modulo 5. -/
theorem tilt_power (n : ℕ) : ∃ a b : ℤ, (Binary.power (· * ·) tilt n).1.1.re * 5 ^ (n + 1) = 5 * a + 3 ∧
    (Binary.power (· * ·) tilt n).1.1.imI * 5 ^ (n + 1) = 5 * b + 4 := by
  induction n with
  | zero =>
    refine ⟨0, 0, ?_, ?_⟩
    · show tilt.1.1.re * 5 ^ (0 + 1) = _; simp [tilt]
    · show tilt.1.1.imI * 5 ^ (0 + 1) = _; simp [tilt]
  | succ n ih =>
    obtain ⟨a, b, h, k⟩ := ih
    have s : Binary.power (· * ·) tilt (n + 1) = Binary.power (· * ·) tilt n * tilt := rfl
    rw [s, mul_val]
    generalize (Binary.power (· * ·) tilt n).1 = c at *
    have x : (c * tilt.1).1.re = 3 / 5 * c.1.re - 4 / 5 * c.1.imI := by simp [tilt, Quaternion.re_mul]; ring
    have y : (c * tilt.1).1.imI = 4 / 5 * c.1.re + 3 / 5 * c.1.imI := by simp [tilt, Quaternion.imI_mul]; ring
    refine ⟨3 * a - 4 * b - 2, 4 * a + 3 * b + 4, ?_, ?_⟩
    · rw [x, pow_succ]; push_cast; linear_combination 3 * h - 4 * k
    · rw [y, pow_succ]; push_cast; linear_combination 4 * h + 3 * k
theorem tilt_ne (n : ℕ) : Binary.power (· * ·) tilt n ≠ 1 := fun h => by
  obtain ⟨a, _, i, _⟩ := tilt_power n
  rw [h, one_val] at i
  have i : (5 : ℤ) ^ n * 5 = 5 * a + 3 := by
    rw [← pow_succ]; exact_mod_cast (by simpa using i : (5 : ℝ) ^ (n + 1) = 5 * a + 3)
  omega

end Odbas.UnitOctonion
