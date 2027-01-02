import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Division
import Odbas.ExceptZero
import Odbas.LeftRegular
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries

/-! (ℍ, /) -/

namespace binary.quaternion.right_div
open Odbas

private def i : Quaternion ℝ := ⟨0, 1, 0, 0⟩
private def j : Quaternion ℝ := ⟨0, 0, 1, 0⟩
private theorem ij : i * j ≠ j * i := fun h => by
  have := congrArg QuaternionAlgebra.imK h
  norm_num [i, j] at this
private instance : CharZero (Quaternion ℝ) :=
  ⟨fun a b h => by simpa using congrArg QuaternionAlgebra.re h⟩
private theorem i0 : i ≠ 0 := fun h => ij (by rw [h, zero_mul, mul_zero])
private theorem j0 : j ≠ 0 := fun h => ij (by rw [h, zero_mul, mul_zero])
/-- (i/i) / (1/j) is j, and (i/1) / (i/j) is i j i⁻¹. -/
private theorem not_leftSemimedial : ¬ Partial.LeftSemimedial (Division.div : Quaternion ℝ → _) := fun h => by
  have j' : (1 : Quaternion ℝ) / j ≠ 0 := div_ne_zero one_ne_zero j0
  obtain ⟨x, y, ⟨_, rfl⟩, ⟨_, rfl⟩, _, e⟩ := (h i 1 j (i / i / (1 / j))).mp
    ⟨_, _, ⟨i0, rfl⟩, ⟨j0, rfl⟩, j', rfl⟩
  rw [div_self i0, one_div_one_div, div_one, div_eq_mul_inv i j, div_eq_mul_inv, mul_inv_rev, inv_inv,
    ← mul_assoc, mul_inv_eq_iff_eq_mul₀ i0] at e
  exact ij e
private theorem not_medial : ¬ Partial.Medial (Division.div : Quaternion ℝ → _) :=
  fun h => not_leftSemimedial fun a b c v => h a a b c v

theorem closed :
    ¬ Partial.Closed (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_closed Division.no

theorem closed_except :
    Partial.Except.Closed (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  by
  rw [ExceptZero.div_eq_over]; exact ExceptZero.over_closed

theorem unital :
    ¬ Partial.Unital (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.unital_of_no_neutral (Partial.no_neutral Division.no)

theorem left_unital :
    ¬ Partial.LeftUnital (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_leftUnital Division.no

theorem right_unital :
    Partial.RightUnital (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Division.rightUnital

theorem inversible :
    ¬ Partial.Inversible (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.inversible_of_no_neutral (Partial.no_neutral Division.no)

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.leftInversible_of_no_neutral (Partial.no_neutral Division.no)

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.rightInversible_of_no_neutral (Partial.no_neutral Division.no)

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_weaklyInversible Division.no

theorem weakly_inversible_except :
    Partial.Except.WeaklyInversible (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  by
  rw [ExceptZero.div_eq_over]; exact ExceptZero.over_weaklyInversible one_ne_zero (fun _ => mul_inv_cancel₀)

theorem regular :
    ¬ Partial.Regular (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_regular Division.no

theorem regular_except :
    Partial.Except.Regular (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  by
  rw [ExceptZero.div_eq_over]; exact ExceptZero.over_regular ExceptZero.ofField

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_uniquelyRegular Division.no

theorem uniquely_regular_except :
    Partial.Except.UniquelyRegular (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  by
  rw [ExceptZero.div_eq_over]; exact ExceptZero.over_uniquelyRegular ExceptZero.ofField

theorem left_cancellative :
    ¬ Partial.LeftCancellative (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Division.not_leftCancellative

theorem left_cancellative_except :
    Partial.Except.LeftCancellative (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  by
  rw [ExceptZero.div_eq_over]; exact ExceptZero.over_leftCancellative ExceptZero.ofField

theorem right_cancellative :
    Partial.RightCancellative (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Division.rightCancellative

theorem associative :
    ¬ Partial.Associative (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Division.not_associative

theorem flexible :
    ¬ Partial.Flexible (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Division.not_flexible

theorem commutative :
    ¬ Partial.Commutative (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_commutative Division.no (Division.at_one 0)

theorem centerless :
    ¬ Partial.Centerless (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.centerless_of_no_neutral (Partial.no_neutral Division.no)

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.anticommutative_of_no_neutral (Partial.no_neutral Division.no)

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.leftAnticommutative_of_no_neutral (Partial.no_neutral Division.no)

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.rightAnticommutative_of_no_neutral (Partial.no_neutral Division.no)

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_absorbant Division.no

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_leftAbsorbant Division.no

theorem left_absorbant_where_defined :
    Partial.WhereDefined.LeftAbsorbant (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  by
  rw [ExceptZero.div_eq_over]; exact ExceptZero.over_leftAbsorbant one_ne_zero

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Division.not_rightAbsorbant

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_idempotent Division.no

theorem conservative :
    ¬ Partial.Conservative (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_conservative Division.no

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_unipotent Division.no (Division.at_one 1)

theorem unipotent_where_defined :
    Partial.WhereDefined.Unipotent (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  by
  rw [ExceptZero.div_eq_over]; exact ExceptZero.over_unipotent (fun _ => mul_inv_cancel₀)

theorem periodic :
    ¬ Partial.Periodic (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.periodic_of_no_neutral (Partial.no_neutral Division.no)

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Division.not_leftZeropotent

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_rightZeropotent Division.no (Division.at_one 1)

theorem well_defined :
    Partial.WellDefined (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Division.wellDefined

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_leftUnar Division.no (Division.at_one 1)

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Division.not_rightUnar

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_leftZero Division.no

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_rightZero Division.no

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Division.not_leftAutodistributive

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Division.not_rightAutodistributive

theorem power_associative :
    ¬ Partial.PowerAssociative (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Division.not_powerAssociative

theorem moufang :
    ¬ Partial.Moufang (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Division.not_moufang

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Division.not_leftAlternative

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Division.not_rightAlternative

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  not_leftSemimedial

theorem right_semimedial :
    Partial.RightSemimedial (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Division.rightSemimedial

theorem medial :
    ¬ Partial.Medial (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  not_medial

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Division.jordanIdentity

theorem central :
    ¬ Partial.Central (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_central Division.no

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_leftDivisible Division.no

theorem left_divisible_except :
    Partial.Except.LeftDivisible (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  by
  rw [ExceptZero.div_eq_over]; exact ExceptZero.over_leftDivisible ExceptZero.ofField

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Division.not_rightDivisible

theorem right_divisible_except :
    Partial.Except.RightDivisible (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) 0 :=
  by
  rw [ExceptZero.div_eq_over]; exact ExceptZero.over_rightDivisible ExceptZero.ofField

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    ¬ Partial.TorsionFree (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Repeats.not_complete_of (z := 0) (b := 1) (fun _ h => absurd rfl h.1) one_ne_zero

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent :
    ¬ Partial.Nilpotent (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable :
    ¬ Partial.Solvable (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_solvable_of closed

theorem simple :
    ¬ Partial.Simple (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  LeftRegular.not_of_unital well_defined right_unital idempotent

theorem radicable :
    ¬ Partial.Radicable (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Radicable.Parts.not_square (a := 0) fun x ⟨b, e⟩ => b (by simpa using e)

private def turned (a : Quaternion ℝ) : Quaternion ℝ := ⟨a.re, -a.imI, -a.imJ, a.imK⟩
private theorem back (a : Quaternion ℝ) : turned (turned a) = a := by ext <;> simp [turned]
private theorem turned_mul (a b : Quaternion ℝ) : turned (a * b) = turned a * turned b := by ext <;> simp [turned] <;> ring
private theorem turned_ne {a : Quaternion ℝ} (h : a ≠ 0) : turned a ≠ 0 := fun e => h (by rw [← back a, e]; ext <;> simp [turned])
private theorem turned_inv {a : Quaternion ℝ} (h : a ≠ 0) : turned a⁻¹ = (turned a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← turned_mul, inv_mul_cancel₀ h]; ext <;> simp [turned]
private theorem moves : turned ⟨0, 1, 0, 0⟩ ≠ ⟨0, 1, 0, 0⟩ := fun h => by
  have h : (-1 : ℝ) = 1 := congrArg (·.imI) h
  norm_num at h

theorem rigid :
    ¬ Partial.Rigid (fun a b c => b ≠ 0 ∧ a / b = c : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ → Prop) :=
  Symmetries.not_rigid_part turned back (fun a b v ⟨n, e⟩ => ⟨turned_ne n, by
    rw [← e, div_eq_mul_inv, div_eq_mul_inv, turned_mul, turned_inv n]⟩) moves

end binary.quaternion.right_div
