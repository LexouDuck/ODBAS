import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.AddCircle.Defs
import Odbas.Groups
import Odbas.Radicable
import Odbas.Torsion

/-! (𝕊¹, +) -/

namespace binary.circle.add
open Odbas

/-- The same group, with its law written as a multiplication. -/
private abbrev M := Multiplicative (AddCircle (2 * Real.pi))
/-- A quarter of a turn, twice, is half a turn. -/
private theorem quarter : (Multiplicative.ofAdd ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) : M) *
    Multiplicative.ofAdd ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) ≠ 1 := fun h => by
  have h : ((Real.pi / 2 + Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) = 0 := h
  obtain ⟨n, hn⟩ := AddCircle.coe_eq_zero_iff _ |>.mp h
  rw [zsmul_eq_mul, add_halves] at hn
  have : (n : ℝ) * 2 = 1 := mul_right_cancel₀ Real.pi_ne_zero (by rw [one_mul, mul_assoc, hn])
  have : n * 2 = 1 := by exact_mod_cast this
  omega

theorem well_defined :
    Binary.WellDefined ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.wellDefined (G := M)

theorem closed :
    Binary.Closed ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.closed (G := M)

theorem unital :
    Binary.Unital ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.unital (G := M)

theorem inversible :
    Binary.Inversible ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.inversible (G := M)

theorem uniquely_regular :
    Binary.UniquelyRegular ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.uniquelyRegular (G := M)

theorem left_cancellative :
    Binary.LeftCancellative ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.leftCancellative (G := M)

theorem right_cancellative :
    Binary.RightCancellative ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.rightCancellative (G := M)

theorem associative :
    Binary.Associative ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.associative (G := M)

theorem commutative :
    Binary.Commutative ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  add_comm

theorem anticommutative :
    ¬ Binary.Anticommutative ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.not_anticommutative (G := M) quarter

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.not_leftAnticommutative (G := M) quarter

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.not_rightAnticommutative (G := M) quarter

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.not_leftAbsorbant (G := M) quarter

theorem right_absorbant :
    ¬ Binary.RightAbsorbant ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.not_rightAbsorbant (G := M) quarter

theorem idempotent :
    ¬ Binary.Idempotent ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.not_idempotent (G := M) quarter

theorem conservative :
    ¬ Binary.Conservative ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.not_conservative (G := M) quarter

theorem unipotent :
    ¬ Binary.Unipotent ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.not_unipotent (G := M) quarter

theorem periodic :
    ¬ Binary.Periodic ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  fun ⟨e, h, k⟩ => by
  -- √2 turns: a whole number of times this is never a whole number of turns
  obtain ⟨n, hn⟩ := k ((2 * Real.pi * √2 : ℝ) : AddCircle (2 * Real.pi))
  rw [Groups.only (G := M) h] at hn
  have hn := (Groups.power_eq (G := M) _ n).symm.trans hn
  have hn : (((n + 1) • (2 * Real.pi * √2) : ℝ) : AddCircle (2 * Real.pi)) = 0 := hn
  obtain ⟨m, hm⟩ := AddCircle.coe_eq_zero_iff _ |>.mp hn
  rw [zsmul_eq_mul, nsmul_eq_mul] at hm
  have pi := Real.pi_pos
  have : (m : ℝ) = (n + 1 : ℕ) * √2 :=
    mul_right_cancel₀ (b := 2 * Real.pi) (by positivity) (by rw [hm]; ring)
  exact (irrational_sqrt_two.natCast_mul n.succ_ne_zero) ⟨m, by exact_mod_cast this⟩

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.not_leftZeropotent (G := M) quarter

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.not_rightZeropotent (G := M) quarter

theorem left_unar :
    ¬ Binary.LeftUnar ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.not_leftUnar (G := M) quarter

theorem right_unar :
    ¬ Binary.RightUnar ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.not_rightUnar (G := M) quarter

theorem left_zero :
    ¬ Binary.LeftZero ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.not_leftZero (G := M) quarter

theorem right_zero :
    ¬ Binary.RightZero ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.not_rightZero (G := M) quarter

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.not_leftAutodistributive (G := M) quarter

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.not_rightAutodistributive (G := M) quarter

theorem medial :
    Binary.Medial ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.medial (G := M)

theorem central :
    ¬ Binary.Central ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.not_central (G := M) quarter

theorem left_divisible :
    Binary.LeftDivisible ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.leftDivisible (G := M)

theorem right_divisible :
    Binary.RightDivisible ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Groups.rightDivisible (G := M)

theorem torsion_free :
    ¬ Binary.TorsionFree ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Torsion.circle

theorem radicable :
    Binary.Radicable ((· + ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  Radicable.circle

end binary.circle.add
