import Mathlib.Tactic.LinearCombination
import Odbas.Octonions

/-! "Divides" on the sedenions, where a product can be 0 when neither number is. There, each number that is
not 0 divides 1, and 1 divides all numbers; but some numbers do not divide all the others.

To show that `a` does not divide `b`, we find a sum of the parts of a number that is 0 for each `a * c`,
whatever `c` is, and not for `b`. -/

namespace Odbas.Sedenion
open Hypercomplex

/-- `a` divides `b`. -/
abbrev Divides (a b : Sedenion) : Prop := ∃ c, b = a * c

theorem divides_refl (a : Sedenion) : Divides a a := ⟨1, (mul_one a).symm⟩
theorem one_divides (a : Sedenion) : Divides 1 a := ⟨a, (one_mul a).symm⟩
theorem divides_zero (a : Sedenion) : Divides a 0 := ⟨0, (mul_zero a).symm⟩
theorem divides_one {a : Sedenion} (h : a ≠ 0) : Divides a 1 := ⟨a⁻¹, (mul_inv h).symm⟩
theorem zero_divides {a : Sedenion} : Divides 0 a ↔ a = 0 :=
  ⟨fun ⟨c, h⟩ => by rw [h, zero_mul], fun h => h ▸ divides_zero 0⟩
theorem not_zero_divides_one : ¬ Divides 0 1 := fun h => one_ne_zero (zero_divides.mp h)

theorem y_ne_one : y ≠ 1 := fun h => by
  have := congrArg (·.1.1.imK) h; norm_num [y] at this
theorem y_ne_z : y ≠ z := fun h => by
  have := congrArg (·.1.1.imK) h; norm_num [y, z] at this

theorem y_not_z : ¬ Divides y z := fun ⟨c, h⟩ => by
  have a := congrArg (·.1.2.imJ) h
  have b := congrArg (·.2.2.imK) h
  simp [y, z] at a b
  linarith
theorem z_not_y : ¬ Divides z y := fun ⟨c, h⟩ => by
  have a := congrArg (·.1.1.imK) h
  have b := congrArg (·.2.1.imJ) h
  simp [y, z] at a b
  linarith

/-! #### Three numbers that go round

`u` divides `y`, which divides `v`, which divides `u`; but not the other way. -/

def v : Sedenion := ⟨⟨⟨0, -1, 0, 0⟩, ⟨-1, 0, 0, 0⟩⟩, ⟨⟨0, 0, -1, 0⟩, ⟨0, 1, 0, 0⟩⟩⟩
def u : Sedenion := ⟨⟨⟨1, 0, -1, 0⟩, ⟨0, 1, 0, -1⟩⟩, ⟨⟨0, -1, 0, -1⟩, ⟨-1, 0, 1, 0⟩⟩⟩
theorem u_y : Divides u y := ⟨⟨⟨⟨0, 1 / 2, 0, 0⟩, 0⟩, ⟨⟨0, 0, 1 / 2, 0⟩, 0⟩⟩, by
  ext <;> norm_num [u, y]⟩
theorem y_v : Divides y v := ⟨⟨⟨⟨-1 / 2, 0, 1 / 2, 0⟩, ⟨0, 0, 0, 1⟩⟩, ⟨⟨0, 1 / 2, 0, 1 / 2⟩, 0⟩⟩, by
  ext <;> norm_num [v, y]⟩
theorem v_u : Divides v u := ⟨⟨⟨⟨0, 1, 0, -1⟩, 0⟩, 0⟩, by
  ext <;> norm_num [v, u]⟩
theorem y_not_u : ¬ Divides y u := fun ⟨c, h⟩ => by
  have a := congrArg (·.1.2.imI) h
  have b := congrArg (·.2.2.re) h
  simp [y, u] at a b
  linarith
theorem v_not_y : ¬ Divides v y := fun ⟨c, h⟩ => by
  have a := congrArg (·.1.1.imI) h
  have b := congrArg (·.1.1.imK) h
  have d := congrArg (·.1.2.re) h
  have e := congrArg (·.1.2.imJ) h
  have f := congrArg (·.2.2.imK) h
  simp [y, v] at a b d e f
  linarith

/-! #### Endlessly many numbers, none of which divides another -/

def w (n : ℕ) : Sedenion := ⟨⟨⟨0, 1 + (n : ℝ) ^ 2, 0, 0⟩, 0⟩, ⟨⟨0, 0, 1 - (n : ℝ) ^ 2, 0⟩, ⟨2 * n, 0, 0, 0⟩⟩⟩
theorem w_not_w {m n : ℕ} (k : n ≠ m) : ¬ Divides (w n) (w m) := fun ⟨c, h⟩ => by
  have a := congrArg (·.1.2.imK) h
  have b := congrArg (·.2.1.imJ) h
  have d := congrArg (·.2.2.re) h
  simp [w] at a b d
  have e : ((m : ℝ) - n) * (1 + n * m) = 0 := by
    linear_combination ((1 + (n : ℝ) ^ 2) * a - 2 * n * b + (1 - (n : ℝ) ^ 2) * d) / 2
  rcases mul_eq_zero.mp e with e | e
  · exact k (by exact_mod_cast (sub_eq_zero.mp e).symm)
  · have : (0 : ℝ) ≤ n * m := by positivity
    linarith

end Odbas.Sedenion
