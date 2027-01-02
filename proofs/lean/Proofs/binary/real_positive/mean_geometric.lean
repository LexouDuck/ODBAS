import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.GeometricMeans
import Odbas.Symmetries

/-! (ℝ⁺*, mean_G) -/

namespace binary.real_positive.mean_geometric
open Odbas

private def one : {x : ℝ // 0 < x} := ⟨1, by norm_num⟩
private def two : {x : ℝ // 0 < x} := ⟨2, by norm_num⟩
/-- It is the arithmetic mean of the logarithms. -/
private theorem geometric : Averages.Mean (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x})
    (fun a => Real.log a.1) one two :=
  GeometricMeans.Geometric.mean (v := Subtype.val) ⟨Subtype.ext, fun _ _ => rfl⟩ (fun a => a.2)
    fun h => by have := congrArg Subtype.val h; norm_num [one, two] at this

theorem well_defined :
    Binary.WellDefined (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Averages.wellDefined

theorem closed :
    Binary.Closed (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Averages.closed

theorem unital :
    ¬ Binary.Unital (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_unital

theorem left_unital :
    ¬ Binary.LeftUnital (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_leftUnital

theorem right_unital :
    ¬ Binary.RightUnital (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_rightUnital

theorem inversible :
    ¬ Binary.Inversible (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_inversible

theorem left_inversible :
    ¬ Binary.LeftInversible (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_leftInversible

theorem right_inversible :
    ¬ Binary.RightInversible (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_rightInversible

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_weaklyInversible

theorem regular :
    Binary.Regular (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Averages.regular geometric.average

theorem uniquely_regular :
    Binary.UniquelyRegular (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.uniquelyRegular

theorem left_cancellative :
    Binary.LeftCancellative (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.leftCancellative

theorem right_cancellative :
    Binary.RightCancellative (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.rightCancellative

theorem associative :
    ¬ Binary.Associative (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_associative

theorem flexible :
    Binary.Flexible (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Averages.flexible geometric.average

theorem commutative :
    Binary.Commutative (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Averages.commutative geometric.average

theorem centerless :
    ¬ Binary.Centerless (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_centerless

theorem anticommutative :
    ¬ Binary.Anticommutative (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_anticommutative

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_leftAnticommutative

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_rightAnticommutative

theorem absorbant :
    ¬ Binary.Absorbant (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_absorbant

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_leftAbsorbant

theorem right_absorbant :
    ¬ Binary.RightAbsorbant (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_rightAbsorbant

theorem idempotent :
    Binary.Idempotent (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Averages.idempotent geometric.average

theorem conservative :
    ¬ Binary.Conservative (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_conservative

theorem unipotent :
    ¬ Binary.Unipotent (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_unipotent

theorem periodic :
    ¬ Binary.Periodic (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_periodic

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_leftZeropotent

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_rightZeropotent

theorem left_unar :
    ¬ Binary.LeftUnar (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_leftUnar

theorem right_unar :
    ¬ Binary.RightUnar (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_rightUnar

theorem left_zero :
    ¬ Binary.LeftZero (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_leftZero

theorem right_zero :
    ¬ Binary.RightZero (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_rightZero

theorem left_autodistributive :
    Binary.LeftAutodistributive (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Averages.leftAutodistributive geometric.average

theorem right_autodistributive :
    Binary.RightAutodistributive (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Averages.rightAutodistributive geometric.average

theorem moufang :
    ¬ Binary.Moufang (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_moufang

theorem left_alternative :
    ¬ Binary.LeftAlternative (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_leftAlternative

theorem right_alternative :
    ¬ Binary.RightAlternative (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_rightAlternative

theorem left_semimedial :
    Binary.LeftSemimedial (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Averages.leftSemimedial geometric.average

theorem right_semimedial :
    Binary.RightSemimedial (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Averages.rightSemimedial geometric.average

theorem medial :
    Binary.Medial (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Averages.medial geometric.average

theorem jordan_identity :
    Binary.JordanIdentity (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Averages.jordanIdentity geometric.average

theorem central :
    ¬ Binary.Central (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.not_central

theorem left_divisible :
    Binary.LeftDivisible (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.leftDivisible fun x => ⟨⟨Real.exp x, Real.exp_pos x⟩, Real.log_exp x⟩

theorem right_divisible :
    Binary.RightDivisible (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  geometric.rightDivisible fun x => ⟨⟨Real.exp x, Real.exp_pos x⟩, Real.log_exp x⟩

theorem left_involutory :
    ¬ Binary.LeftInvolutory (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun h => by
    -- √(1 × √(1 × 16)) = 2
    have h := congrArg Subtype.val (h ⟨1, one_pos⟩ ⟨16, by norm_num⟩)
    have h : √(1 * √(1 * 16)) = (16 : ℝ) := h
    rw [one_mul, one_mul, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at h
    norm_num at h

theorem rigid :
    ¬ Binary.Rigid (fun a b => ⟨√(a.1 * b.1), Real.sqrt_pos.mpr (mul_pos a.2 b.2)⟩ : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Symmetries.not_rigid (fun x => ⟨x.1⁻¹, inv_pos.mpr x.2⟩) (fun a => Subtype.ext (inv_inv a.1)) (fun a b => Subtype.ext (by
    show (√(a.1 * b.1))⁻¹ = √(a.1⁻¹ * b.1⁻¹); rw [← mul_inv, Real.sqrt_inv])) (a := ⟨2, two_pos⟩) fun h => by
    have h := congrArg Subtype.val h; norm_num at h

end binary.real_positive.mean_geometric
