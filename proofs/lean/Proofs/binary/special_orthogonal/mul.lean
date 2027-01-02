import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Odbas.Groups
import Odbas.Torsion
import Odbas.Towers

/-! (SO(n), ×) -/

namespace binary.special_orthogonal.mul
open Odbas

/-- A rotation of the plane. -/
private noncomputable def turn (t : ℝ) : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨!![Real.cos t, -Real.sin t; Real.sin t, Real.cos t], by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination Real.sin_sq_add_cos_sq t
    · rw [Matrix.det_fin_two_of]; linear_combination Real.sin_sq_add_cos_sq t⟩
private theorem turn_ne {t : ℝ} (h : Real.cos t ≠ 1) : turn t ≠ 1 := fun e => h <| by
  have := congrFun (congrFun (congrArg Subtype.val e) 0) 0; simpa [turn] using this
private theorem turn_mul (s t : ℝ) : turn s * turn t = turn (s + t) := Subtype.ext <| by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
private theorem turn_comm (a : Matrix.specialOrthogonalGroup (Fin 2) ℝ) : turn Real.pi * a = a * turn Real.pi :=
  Subtype.ext <| by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [turn, Matrix.mul_apply, Fin.sum_univ_two]
private theorem quarter : turn (Real.pi / 2) * turn (Real.pi / 2) ≠ 1 := by
  rw [turn_mul, add_halves]; exact turn_ne (by rw [Real.cos_pi]; norm_num)
/-- The rotation of the triangle with sides 3, 4 and 5. -/
private noncomputable def tilt : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨!![3 / 5, -4 / 5; 4 / 5, 3 / 5], by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_two] <;> norm_num
    · rw [Matrix.det_fin_two_of]; norm_num⟩
/-- Its powers, written with the denominator 5ⁿ⁺¹, have numerators that are 3 and 4 modulo 5. -/
private theorem tilt_pow (n : ℕ) : ∃ a b : ℤ,
    (tilt ^ (n + 1)).1 0 0 * 5 ^ (n + 1) = 5 * a + 3 ∧ (tilt ^ (n + 1)).1 1 0 * 5 ^ (n + 1) = 5 * b + 4 := by
  induction n with
  | zero => exact ⟨0, 0, by simp [tilt], by simp [tilt]⟩
  | succ n ih =>
    obtain ⟨a, b, h, k⟩ := ih
    have x : (tilt ^ (n + 1 + 1)).1 0 0 = 3 / 5 * (tilt ^ (n + 1)).1 0 0 - 4 / 5 * (tilt ^ (n + 1)).1 1 0 := by
      rw [pow_succ' tilt (n + 1), Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp [tilt]; ring
    have y : (tilt ^ (n + 1 + 1)).1 1 0 = 4 / 5 * (tilt ^ (n + 1)).1 0 0 + 3 / 5 * (tilt ^ (n + 1)).1 1 0 := by
      rw [pow_succ' tilt (n + 1), Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp [tilt]
    rw [x, y]; clear x y
    generalize (tilt ^ (n + 1)).1 0 0 = x at *
    generalize (tilt ^ (n + 1)).1 1 0 = y at *
    refine ⟨3 * a - 4 * b - 2, 4 * a + 3 * b + 4, ?_, ?_⟩
    · rw [pow_succ]; push_cast; linear_combination 3 * h - 4 * k
    · rw [pow_succ]; push_cast; linear_combination 4 * h + 3 * k
/-- Two quarter turns in space, around different axes. -/
private noncomputable def x : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨!![1, 0, 0; 0, 0, -1; 0, 1, 0], by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_three]
    · simp [Matrix.det_fin_three]⟩
private noncomputable def z : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨!![0, -1, 0; 1, 0, 0; 0, 0, 1], by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_three]
    · simp [Matrix.det_fin_three]⟩
private theorem xz : x * z ≠ z * x := fun h => by
  have h := congrFun (congrFun (congrArg Subtype.val h) 0) 2
  simp [x, z, Matrix.mul_apply, Fin.sum_univ_three] at h

theorem closed :
    ∀ (n : ℕ) [NeZero n], Binary.Closed ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun _ _ => Groups.closed

theorem well_defined :
    ∀ (n : ℕ) [NeZero n], Binary.WellDefined ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun _ _ => Groups.wellDefined

theorem associative :
    ∀ (n : ℕ) [NeZero n], Binary.Associative ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun _ _ => Groups.associative

theorem unital :
    ∀ (n : ℕ) [NeZero n], Binary.Unital ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun _ _ => Groups.unital

theorem inversible :
    ∀ (n : ℕ) [NeZero n], Binary.Inversible ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun _ _ => Groups.inversible

theorem left_cancellative :
    ∀ (n : ℕ) [NeZero n], Binary.LeftCancellative ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun _ _ => Groups.leftCancellative

theorem right_cancellative :
    ∀ (n : ℕ) [NeZero n], Binary.RightCancellative ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun _ _ => Groups.rightCancellative

theorem uniquely_regular :
    ∀ (n : ℕ) [NeZero n], Binary.UniquelyRegular ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun _ _ => Groups.uniquelyRegular

theorem left_divisible :
    ∀ (n : ℕ) [NeZero n], Binary.LeftDivisible ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun _ _ => Groups.leftDivisible

theorem right_divisible :
    ∀ (n : ℕ) [NeZero n], Binary.RightDivisible ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun _ _ => Groups.rightDivisible

theorem anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Anticommutative ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_anticommutative quarter (h 2)

theorem left_anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAnticommutative ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_leftAnticommutative quarter (h 2)

theorem right_anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAnticommutative ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_rightAnticommutative quarter (h 2)

theorem unipotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Unipotent ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_unipotent quarter (h 2)

theorem idempotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Idempotent ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_idempotent quarter (h 2)

theorem conservative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Conservative ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_conservative quarter (h 2)

theorem left_absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAbsorbant ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_leftAbsorbant quarter (h 2)

theorem right_absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAbsorbant ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_rightAbsorbant quarter (h 2)

theorem left_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZeropotent ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_leftZeropotent quarter (h 2)

theorem right_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightZeropotent ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_rightZeropotent quarter (h 2)

theorem left_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftUnar ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_leftUnar quarter (h 2)

theorem right_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightUnar ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_rightUnar quarter (h 2)

theorem left_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZero ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_leftZero quarter (h 2)

theorem right_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightZero ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_rightZero quarter (h 2)

theorem left_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAutodistributive ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_leftAutodistributive quarter (h 2)

theorem right_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAutodistributive ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_rightAutodistributive quarter (h 2)

theorem central :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Central ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_central quarter (h 2)

theorem commutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Commutative ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_commutative xz (h 3)

theorem left_semimedial :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftSemimedial ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_leftSemimedial xz (h 3)

theorem right_semimedial :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightSemimedial ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_rightSemimedial xz (h 3)

theorem medial :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Medial ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Groups.not_medial xz (h 3)

theorem periodic :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Periodic ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => by
  obtain ⟨e, u, p⟩ := h 2
  obtain ⟨k, h⟩ := p tilt
  rw [Groups.only u, Groups.power_eq] at h
  obtain ⟨a, _, i, _⟩ := tilt_pow k
  rw [h] at i
  have i : (5 : ℤ) ^ k * 5 = 5 * a + 3 := by
    rw [← pow_succ]; exact_mod_cast (by simpa using i : (5 : ℝ) ^ (k + 1) = 5 * a + 3)
  omega

theorem centerless :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Centerless ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Binary.not_centerless (z := turn Real.pi) Groups.neutral turn_comm
    (turn_ne (by rw [Real.cos_pi]; norm_num)) (h 2)

theorem torsion_free :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.TorsionFree ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => Torsion.special_orthogonal (h 2)

theorem simple :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Simple ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => by
  -- with n = 1, there is only the identity
  have : Subsingleton (Matrix.specialOrthogonalGroup (Fin 1) ℝ) := ⟨fun a b => by
    have all (x : Matrix.specialOrthogonalGroup (Fin 1) ℝ) : x.1 0 0 = 1 := by
      have := (Matrix.mem_specialOrthogonalGroup_iff.mp x.2).2; rwa [Matrix.det_fin_one] at this
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, all, all]⟩
  exact Towers.not_simple_one (h 1)

theorem solvable :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Solvable ((· * ·) : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h =>
  -- the matrices of the even permutations of 5 elements
  Towers.not_solvable_bigger (((Matrix.permMatrixHom (n := Fin 5) (R := ℝ)).comp (alternatingGroup (Fin 5)).subtype).codRestrict
      (Matrix.specialOrthogonalGroup (Fin 5) ℝ) fun s => by
        rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
        constructor
        · show (s.1⁻¹).permMatrix ℝ * star ((s.1⁻¹).permMatrix ℝ) = 1
          rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]; simp
        · show ((s.1⁻¹).permMatrix ℝ).det = 1
          rw [Matrix.det_permutation, Equiv.Perm.sign_inv, Equiv.Perm.mem_alternatingGroup.mp s.2]; simp)
    (fun _ _ e => Subtype.ext (Towers.permMatrix_injective (congrArg Subtype.val e))) Towers.not_solvable_alternating (h 5)

end binary.special_orthogonal.mul
