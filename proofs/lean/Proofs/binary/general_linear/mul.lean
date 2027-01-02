import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Groups
import Odbas.Radicable
import Odbas.Torsion
import Odbas.Towers

/-! (GL(n,ℝ), ×) -/

namespace binary.general_linear.mul
open Odbas

/-- Twice the identity, which commutes with all the others. -/
private noncomputable def two (n : ℕ) : Matrix.GeneralLinearGroup (Fin n) ℝ where
  val := (2 : ℝ) • 1
  inv := (1 / 2 : ℝ) • 1
  val_inv := by rw [smul_mul_smul_comm, one_mul]; norm_num
  inv_val := by rw [smul_mul_smul_comm, one_mul]; norm_num
private theorem entry (n k : ℕ) [NeZero n] : (two n ^ k).val 0 0 = 2 ^ k := by
  rw [Units.val_pow_eq_pow_val, two, smul_pow, one_pow, Matrix.smul_apply, Matrix.one_apply_eq]
  simp
private theorem never (n k : ℕ) [NeZero n] : two n ^ (k + 1) ≠ 1 := fun h => by
  have := entry n (k + 1)
  rw [h, Units.val_one, Matrix.one_apply_eq] at this
  exact (one_lt_pow₀ (one_lt_two (α := ℝ)) k.succ_ne_zero).ne this
private theorem commutes (n : ℕ) (a : Matrix.GeneralLinearGroup (Fin n) ℝ) : two n * a = a * two n :=
  Units.ext (by
    show (2 : ℝ) • (1 : Matrix _ _ ℝ) * a.val = a.val * (2 : ℝ) • 1
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
private theorem sq : two 1 * two 1 ≠ 1 := fun h => never 1 1 (by rw [pow_two]; exact h)
/-- Two ways to shear the plane, along each axis. -/
private def u : Matrix.GeneralLinearGroup (Fin 2) ℝ where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]
private def v : Matrix.GeneralLinearGroup (Fin 2) ℝ where
  val := !![1, 0; 1, 1]
  inv := !![1, 0; -1, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]
private theorem uv : u * v ≠ v * u := fun h => by
  have h := congrArg (fun m => m.val 0 0) h
  simp [u, v, Matrix.mul_apply, Fin.sum_univ_two] at h

theorem closed :
    ∀ (n : ℕ) [NeZero n], Binary.Closed ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun _ _ => Groups.closed

theorem well_defined :
    ∀ (n : ℕ) [NeZero n], Binary.WellDefined ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun _ _ => Groups.wellDefined

theorem associative :
    ∀ (n : ℕ) [NeZero n], Binary.Associative ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun _ _ => Groups.associative

theorem unital :
    ∀ (n : ℕ) [NeZero n], Binary.Unital ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun _ _ => Groups.unital

theorem inversible :
    ∀ (n : ℕ) [NeZero n], Binary.Inversible ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun _ _ => Groups.inversible

theorem left_cancellative :
    ∀ (n : ℕ) [NeZero n], Binary.LeftCancellative ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun _ _ => Groups.leftCancellative

theorem right_cancellative :
    ∀ (n : ℕ) [NeZero n], Binary.RightCancellative ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun _ _ => Groups.rightCancellative

theorem uniquely_regular :
    ∀ (n : ℕ) [NeZero n], Binary.UniquelyRegular ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun _ _ => Groups.uniquelyRegular

theorem left_divisible :
    ∀ (n : ℕ) [NeZero n], Binary.LeftDivisible ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun _ _ => Groups.leftDivisible

theorem right_divisible :
    ∀ (n : ℕ) [NeZero n], Binary.RightDivisible ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun _ _ => Groups.rightDivisible

theorem anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Anticommutative ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_anticommutative sq (h 1)

theorem left_anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAnticommutative ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_leftAnticommutative sq (h 1)

theorem right_anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAnticommutative ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_rightAnticommutative sq (h 1)

theorem unipotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Unipotent ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_unipotent sq (h 1)

theorem idempotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Idempotent ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_idempotent sq (h 1)

theorem conservative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Conservative ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_conservative sq (h 1)

theorem left_absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAbsorbant ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_leftAbsorbant sq (h 1)

theorem right_absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAbsorbant ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_rightAbsorbant sq (h 1)

theorem left_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZeropotent ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_leftZeropotent sq (h 1)

theorem right_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightZeropotent ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_rightZeropotent sq (h 1)

theorem left_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftUnar ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_leftUnar sq (h 1)

theorem right_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightUnar ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_rightUnar sq (h 1)

theorem left_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZero ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_leftZero sq (h 1)

theorem right_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightZero ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_rightZero sq (h 1)

theorem left_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAutodistributive ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_leftAutodistributive sq (h 1)

theorem right_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAutodistributive ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_rightAutodistributive sq (h 1)

theorem central :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Central ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_central sq (h 1)

theorem commutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Commutative ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_commutative uv (h 2)

theorem left_semimedial :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftSemimedial ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_leftSemimedial uv (h 2)

theorem right_semimedial :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightSemimedial ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_rightSemimedial uv (h 2)

theorem medial :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Medial ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Groups.not_medial uv (h 2)

theorem periodic :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Periodic ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => by
  obtain ⟨e, u, p⟩ := h 1
  obtain ⟨k, h⟩ := p (two 1)
  rw [Groups.only u, Groups.power_eq] at h; exact never 1 k h

theorem centerless :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Centerless ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => by
  have c := Binary.not_centerless (z := two 1) Groups.neutral (commutes 1) fun h => never 1 0 (by rw [zero_add, pow_one]; exact h)
  exact c (h 1)

theorem torsion_free :
    ∀ (n : ℕ) [NeZero n], ¬ Binary.TorsionFree ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun n _ => Torsion.general_linear n

theorem solvable :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Solvable ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h =>
  -- the matrices of the permutations of 5 elements
  Towers.not_solvable_bigger (Matrix.permMatrixHom (n := Fin 5) (R := ℝ)).toHomUnits
    (fun _ _ e => Towers.permMatrix_injective (congrArg Units.val e)) Towers.not_solvable_symmetric (h 5)

theorem simple :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Simple ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => commutative fun n _ => Classical.byContradiction fun c =>
  Towers.not_simple_center (fun a => (commutes n a).symm) (fun e => never n 0 ((pow_one _).trans e)) c (h n)

theorem radicable :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Radicable ((· * ·) : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => Radicable.not_square (a := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(-1 : ℝ)] (by simp)) (fun x e => by
    have e := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 1) ℝ => Matrix.det g.val) e
    simp only [Units.val_mul, Matrix.det_mul] at e
    have : x.val.det * x.val.det = -1 := e.trans (by simp [Matrix.GeneralLinearGroup.mkOfDetNeZero])
    nlinarith [mul_self_nonneg x.val.det]) (h 1)

end binary.general_linear.mul
