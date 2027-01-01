import Odbas.Divisibility
import Odbas.Hypercomplex

/-! What holds for the octonions and not for the sedenions, or the reverse: these are compared part
by part. -/

namespace Odbas

/-- For an equation with letters: compares the 8 or 16 parts. -/
local macro "parts" : tactic => `(tactic|
  (ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring))

/-! ### The octonions -/

namespace Octonion
open Hypercomplex

theorem leftAlternative : Binary.LeftAlternative ((· * ·) : Octonion → Octonion → Octonion) := by
  intro a b; parts
theorem rightAlternative : Binary.RightAlternative ((· * ·) : Octonion → Octonion → Octonion) := by
  intro a b; parts
theorem flexible : Binary.Flexible ((· * ·) : Octonion → Octonion → Octonion) := by
  intro a b; parts
set_option maxHeartbeats 4000000 in
theorem moufang : Binary.Moufang ((· * ·) : Octonion → Octonion → Octonion) := by
  intro a b c; parts


instance : _root_.NoZeroDivisors Octonion := ⟨fun {a b} h => by
  by_contra! n
  exact n.1 (by rw [← mul_div rightAlternative n.2 a, h, zero_mul])⟩
theorem uniquelyRegular : Binary.UniquelyRegular ((· * ·) : Octonion → Octonion → Octonion) :=
  fun a => by
    rcases eq_or_ne a 0 with rfl | h
    · exact ⟨0, ⟨by simp, by simp⟩, fun y ⟨_, g⟩ => by simpa using g.symm⟩
    · refine ⟨a⁻¹, ⟨by simp only [mul_inv h, one_mul], by simp only [inv_mul h, one_mul]⟩,
        fun y ⟨g, _⟩ => ?_⟩
      have g : a * y * a = a := g
      have : a * y = 1 := by rw [← mul_div rightAlternative h (a * y), g, mul_inv h]
      rw [← div_mul_left leftAlternative h y, this, mul_one]
/-- Each element that is not 0 divides all the others, from the left. -/
theorem divides : Divisibility.Divides (fun a b : Octonion => ∃ c, b = a * c) 0 where
  iff a b := by
    constructor
    · rintro ⟨c, rfl⟩
      rcases eq_or_ne a 0 with h | h
      exacts [.inr (by rw [h, zero_mul]), .inl h]
    · rintro (h | rfl)
      exacts [⟨a⁻¹ * b, (mul_div_left leftAlternative h b).symm⟩, ⟨0, (mul_zero a).symm⟩]
  other := ⟨1, one_ne_zero⟩

/-! Three of the eight parts: `i j ≠ j i`, and `(i j) l ≠ i (j l)`. -/
def i : Octonion := ⟨⟨0, 1, 0, 0⟩, 0⟩
def j : Octonion := ⟨⟨0, 0, 1, 0⟩, 0⟩
def l : Octonion := ⟨0, 1⟩

theorem i_ne : i ≠ 0 := fun h => by
  have := congrArg (·.1.imI) h; norm_num [i] at this
theorem j_ne : j ≠ 0 := fun h => by
  have := congrArg (·.1.imJ) h; norm_num [j] at this
theorem l_ne : l ≠ 0 := fun h => by
  have := congrArg (·.2.re) h; norm_num [l] at this
theorem ijl : i * j * l ≠ i * (j * l) := fun h => by
  have := congrArg (·.2.imK) h; norm_num [i, j, l] at this
theorem ij : i * j ≠ j * i := fun h => by
  have := congrArg (·.1.imK) h; norm_num [i, j] at this
theorem iij : i * i * (j * 1) ≠ i * j * (i * 1) := fun h => by
  have := congrArg (·.1.imJ) h; norm_num [i, j] at this
theorem jii : 1 * j * (i * i) ≠ 1 * i * (j * i) := fun h => by
  have := congrArg (·.1.imJ) h; norm_num [i, j] at this

theorem not_associative : ¬ Binary.Associative ((· * ·) : Octonion → Octonion → Octonion) :=
  fun h => ijl (h i j l)
theorem not_commutative : ¬ Binary.Commutative ((· * ·) : Octonion → Octonion → Octonion) :=
  fun h => ij (h i j)
theorem not_leftSemimedial :
    ¬ Binary.LeftSemimedial ((· * ·) : Octonion → Octonion → Octonion) := fun h => iij (h i j 1)
theorem not_rightSemimedial :
    ¬ Binary.RightSemimedial ((· * ·) : Octonion → Octonion → Octonion) := fun h => jii (h i 1 j)

private theorem inv_unit {a : Octonion} (h : normSq a = 1) : a⁻¹ = star a := by
  rw [inv_eq, h, _root_.inv_one, one_smul]
private theorem ne {a : Octonion} (h : normSq a = 1) : a ≠ 0 := by
  rintro rfl
  have : normSq (0 : Octonion) = 0 :=
    real_injective (A := Octonion) (by rw [← mul_star, zero_mul, zero_smul])
  exact zero_ne_one (this.symm.trans h)
/-- For numbers whose size is 1. -/
local macro "size" : tactic => `(tactic| (
  show Quaternion.normSq _ + Quaternion.normSq _ = (1 : ℝ)
  norm_num [Quaternion.normSq_def', i, j, l]))
private theorem ni : normSq i = 1 := by size
private theorem nj : normSq j = 1 := by size
private theorem nl : normSq l = 1 := by size
/-- (i/i) / (1/j) is j, and (i/1) / (i/j) is −j. -/
theorem not_leftSemimedial_div : ¬ Partial.LeftSemimedial (div : Octonion → _) := fun h => by
  have j' : (1 : Octonion) / j ≠ 0 := by
    rw [div_eq, one_mul, inv_unit nj]; exact star_ne_zero.mpr (ne nj)
  obtain ⟨x, y, ⟨_, rfl⟩, ⟨_, rfl⟩, _, e⟩ := (h i 1 j (i / i / (1 / j))).mp
    ⟨_, _, ⟨ne ni, rfl⟩, ⟨ne nj, rfl⟩, j', rfl⟩
  have ij : normSq (i * star j) = 1 := by size
  rw [div_self (ne ni), Hypercomplex.div_one, div_eq i j, div_eq 1 j, one_mul, inv_unit nj, div_eq, div_eq, one_mul,
    inv_unit ij, inv_unit (by size)] at e
  have := congrArg (·.1.imJ) e
  norm_num [i, j] at this
/-- (i/l) / (j/j) is −i l, and (i/j) / (l/j) is i l. -/
theorem not_rightSemimedial_div : ¬ Partial.RightSemimedial (div : Octonion → _) := fun h => by
  obtain ⟨x, y, ⟨_, rfl⟩, ⟨_, rfl⟩, _, e⟩ := (h j i l (i / l / (j / j))).mp
    ⟨_, _, ⟨ne nl, rfl⟩, ⟨ne nj, rfl⟩, by rw [div_self (ne nj)]; exact one_ne_zero, rfl⟩
  have lj : normSq (l * star j) = 1 := by size
  rw [div_self (ne nj), Hypercomplex.div_one, div_eq i l, div_eq i j, div_eq l j, inv_unit nl, inv_unit nj, div_eq,
    inv_unit lj] at e
  have := congrArg (·.2.imI) e
  norm_num [i, j, l] at this

end Octonion

/-! ### The sedenions -/

namespace Sedenion
open Hypercomplex Octonion

set_option maxHeartbeats 4000000 in
theorem flexible : Binary.Flexible ((· * ·) : Sedenion → Sedenion → Sedenion) := by
  intro a b; parts

/-- Two of the zero divisors: `y z = 0`. -/
def y : Sedenion := ⟨⟨⟨0, 0, 0, 1⟩, 0⟩, ⟨⟨0, 0, 1, 0⟩, 0⟩⟩
def z : Sedenion := ⟨⟨0, ⟨0, 0, 1, 0⟩⟩, ⟨0, ⟨0, 0, 0, -1⟩⟩⟩
theorem y_mul_z : y * z = 0 := by ext <;> norm_num [y, z]
theorem z_mul_y : z * y = 0 := by ext <;> norm_num [y, z]
theorem star_y : star y = -y := by ext <;> norm_num [y]
theorem star_z : star z = -z := by ext <;> norm_num [z]
theorem y_mul_y : y * y = real (-2) := by ext <;> norm_num [y, real]
theorem z_mul_z : z * z = real (-2) := by ext <;> norm_num [z, real]
theorem y_ne : y ≠ 0 := fun h => by
  have := congrArg (·.1.1.imK) h; norm_num [y] at this
theorem z_ne : z ≠ 0 := fun h => by
  have := congrArg (·.1.2.imJ) h; norm_num [z] at this
theorem not_leftAlternative : ¬ Binary.LeftAlternative ((· * ·) : Sedenion → _) := fun h => by
  have : y * y * z = y * (y * z) := h y z
  rw [y_mul_z, mul_zero, y_mul_y, real, scale_left, one_mul] at this
  exact smul_ne_zero (by norm_num) z_ne this
theorem not_rightAlternative : ¬ Binary.RightAlternative ((· * ·) : Sedenion → _) := fun h => by
  have : z * y * y = z * (y * y) := h y z
  rw [z_mul_y, zero_mul, y_mul_y, real, scale_right, mul_one] at this
  exact smul_ne_zero (by norm_num) z_ne this.symm
theorem not_moufang : ¬ Binary.Moufang ((· * ·) : Sedenion → _) := fun h =>
  not_leftAlternative fun a b => by simpa using (h a 1 b).symm
theorem not_associative : ¬ Binary.Associative ((· * ·) : Sedenion → _) := fun h =>
  not_leftAlternative fun a b => h a a b
theorem not_commutative : ¬ Binary.Commutative ((· * ·) : Sedenion → _) := fun h =>
  Octonion.not_commutative fun a b => by simpa [up_mul, up_eq] using h (up a) (up b)
theorem not_leftSemimedial : ¬ Binary.LeftSemimedial ((· * ·) : Sedenion → _) := fun h =>
  Octonion.not_leftSemimedial fun a b c => by simpa [up_mul, up_eq] using h (up a) (up b) (up c)
theorem not_rightSemimedial : ¬ Binary.RightSemimedial ((· * ·) : Sedenion → _) := fun h =>
  Octonion.not_rightSemimedial fun a b c => by simpa [up_mul, up_eq] using h (up a) (up b) (up c)
/-- For y, both its inverse and its inverse + z are possible. -/
theorem not_uniquelyRegular : ¬ Binary.UniquelyRegular ((· * ·) : Sedenion → _) := fun h => by
  obtain ⟨x, _, only⟩ := h y
  have a := only y⁻¹ ⟨by simp only [mul_inv y_ne, one_mul], by simp only [inv_mul y_ne, one_mul]⟩
  have b := only (y⁻¹ + z) ⟨by simp only [mul_add, mul_inv y_ne, y_mul_z, add_zero, one_mul],
    by simp only [add_mul, inv_mul y_ne, z_mul_y, add_zero, one_mul]⟩
  exact z_ne (by rwa [← a, add_eq_left] at b)
theorem not_rightCancellative_div : ¬ Partial.RightCancellative (div : Sedenion → _) :=
  not_rightCancellative y_ne z_ne (by rw [star_z, mul_neg, y_mul_z, neg_zero])

end Sedenion
end Odbas
