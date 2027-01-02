import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Groups
import Odbas.Radicable
import Odbas.Torsion
import Odbas.Towers
import Odbas.UnitQuaternions

/-! (ℍ*, ×) -/

namespace binary.quaternion_nonzero.mul
open Odbas

private def i : (Quaternion ℝ)ˣ where
  val := ⟨0, 1, 0, 0⟩
  inv := ⟨0, -1, 0, 0⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp
private def j : (Quaternion ℝ)ˣ where
  val := ⟨0, 0, 1, 0⟩
  inv := ⟨0, 0, -1, 0⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp
private noncomputable def two : (Quaternion ℝ)ˣ := Units.mk0 2 fun h => by
  have := congrArg (fun q : Quaternion ℝ => q.re) h; norm_num at this
private theorem ii : i * i ≠ 1 := fun h => by
  have := congrArg (fun q : (Quaternion ℝ)ˣ => q.val.re) h; norm_num [i] at this
private theorem ij : i * j ≠ j * i := fun h => by
  have := congrArg (fun q : (Quaternion ℝ)ˣ => q.val.imK) h; norm_num [i, j] at this
private theorem two_central (a : (Quaternion ℝ)ˣ) : two * a = a * two := Units.ext (by
  show (2 : Quaternion ℝ) * a = a * 2; rw [two_mul, mul_two])

theorem closed : Binary.Closed ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.closed

theorem well_defined :
    Binary.WellDefined ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.wellDefined

theorem associative :
    Binary.Associative ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.associative

theorem unital : Binary.Unital ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.unital

theorem inversible :
    Binary.Inversible ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.inversible

theorem left_cancellative :
    Binary.LeftCancellative ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.leftCancellative

theorem right_cancellative :
    Binary.RightCancellative ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.rightCancellative

theorem uniquely_regular :
    Binary.UniquelyRegular ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.uniquelyRegular

theorem left_divisible :
    Binary.LeftDivisible ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.leftDivisible

theorem right_divisible :
    Binary.RightDivisible ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.rightDivisible

theorem anticommutative :
    ¬ Binary.Anticommutative ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_anticommutative ii

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_leftAnticommutative ii

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_rightAnticommutative ii

theorem unipotent :
    ¬ Binary.Unipotent ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_unipotent ii

theorem idempotent :
    ¬ Binary.Idempotent ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_idempotent ii

theorem conservative :
    ¬ Binary.Conservative ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_conservative ii

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_leftAbsorbant ii

theorem right_absorbant :
    ¬ Binary.RightAbsorbant ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_rightAbsorbant ii

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_leftZeropotent ii

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_rightZeropotent ii

theorem left_unar :
    ¬ Binary.LeftUnar ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_leftUnar ii

theorem right_unar :
    ¬ Binary.RightUnar ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_rightUnar ii

theorem left_zero :
    ¬ Binary.LeftZero ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_leftZero ii

theorem right_zero :
    ¬ Binary.RightZero ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_rightZero ii

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_leftAutodistributive ii

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_rightAutodistributive ii

theorem central :
    ¬ Binary.Central ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_central ii

theorem commutative :
    ¬ Binary.Commutative ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_commutative ij

theorem left_semimedial :
    ¬ Binary.LeftSemimedial ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_leftSemimedial ij

theorem right_semimedial :
    ¬ Binary.RightSemimedial ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_rightSemimedial ij

theorem medial : ¬ Binary.Medial ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Groups.not_medial ij

theorem periodic :
    ¬ Binary.Periodic ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  fun ⟨e, u, p⟩ => by
  obtain ⟨n, h⟩ := p two
  rw [Groups.only u, Groups.power_eq] at h
  have h : (2 : Quaternion ℝ) ^ (n + 1) = 1 := congrArg Units.val h
  have h : ((2 ^ (n + 1) : ℝ) : Quaternion ℝ) = ((1 : ℝ) : Quaternion ℝ) := by
    rw [Quaternion.coe_pow]; exact_mod_cast h
  exact absurd (Quaternion.coe_injective h) (one_lt_pow₀ one_lt_two n.succ_ne_zero).ne.symm

theorem centerless :
    ¬ Binary.Centerless ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Binary.not_centerless (z := two) Groups.neutral two_central fun h => by
  have := congrArg (fun q : (Quaternion ℝ)ˣ => q.val.re) h; norm_num [two] at this

theorem torsion_free :
    ¬ Binary.TorsionFree ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Torsion.minus (R := (Quaternion ℝ)ˣ) fun h => Torsion.minus_ne (R := Quaternion ℝ) (fun h => by
    have h : (2 : ℝ) • (1 : Quaternion ℝ) = 0 := by rw [two_smul]; exact h
    exact (smul_ne_zero two_ne_zero one_ne_zero) h) (congrArg Units.val h)

theorem simple : ¬ Binary.Simple ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Towers.not_simple_center (z := (-1 : (Quaternion ℝ)ˣ)) (fun a => by rw [mul_neg_one, neg_one_mul])
  (fun h => by have := congrArg (fun q : (Quaternion ℝ)ˣ => q.1.re) h; norm_num at this) commutative

theorem solvable : ¬ Binary.Solvable ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  UnitQuaternions.not_solvable

theorem radicable : Binary.Radicable ((· * ·) : (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ → (Quaternion ℝ)ˣ) :=
  Radicable.units_quaternion

end binary.quaternion_nonzero.mul
