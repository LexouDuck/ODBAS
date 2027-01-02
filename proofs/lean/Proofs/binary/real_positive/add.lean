import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Part
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Terms

/-! (ℝ⁺*, +) -/

namespace binary.real_positive.add
open Odbas

private theorem ne (a b : {x : ℝ // 0 < x}) : a + b ≠ b := fun h => by
  have h : a.1 + b.1 = b.1 := congrArg Subtype.val h
  linarith [a.2]
private theorem ne' (a b : {x : ℝ // 0 < x}) : b + a ≠ b := fun h => ne a b ((add_comm a b).trans h)
private def two : {x : ℝ // 0 < x} := ⟨2, two_pos⟩

theorem closed :
    Binary.Closed ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun _ _ => ⟨_, rfl⟩

theorem well_defined :
    Binary.WellDefined ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) := by
  rintro a b c d rfl rfl; rfl

theorem associative :
    Binary.Associative ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  add_assoc

theorem commutative :
    Binary.Commutative ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  add_comm

theorem left_cancellative :
    Binary.LeftCancellative ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun _ _ _ => add_left_cancel

theorem left_unital :
    ¬ Binary.LeftUnital ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun ⟨e, h, _⟩ => ne e e (h e)

theorem right_unital :
    ¬ Binary.RightUnital ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun ⟨e, h, _⟩ => ne' e e (h e)

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun ⟨e, h, _⟩ => h.elim (fun h => ne e e (h e)) fun h => ne' e e (h e)

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun ⟨z, h⟩ => ne' z z (h z)

theorem regular :
    ¬ Binary.Regular ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun h => by
  obtain ⟨x, h⟩ := h 1
  exact ne _ _ h

theorem left_divisible :
    ¬ Binary.LeftDivisible ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h 1 1
  exact ne _ _ h

theorem idempotent :
    ¬ Binary.Idempotent ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun h => ne 1 1 (h 1)

theorem conservative :
    ¬ Binary.Conservative ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun h => (h 1 1).elim (ne 1 1) (ne 1 1)

theorem unipotent :
    ¬ Binary.Unipotent ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun h => by
  have := congrArg Subtype.val (h 1 two)
  norm_num [two] at this

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun h => ne _ _ (h 1 1)

theorem left_unar :
    ¬ Binary.LeftUnar ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun h => by
  have := congrArg Subtype.val (h 1 1 two)
  norm_num [two] at this

theorem left_zero :
    ¬ Binary.LeftZero ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun h => ne' _ _ (h 1 1)

theorem right_zero :
    ¬ Binary.RightZero ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun h => ne _ _ (h 1 1)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun h => by
  have := congrArg Subtype.val (h 1 1 1)
  norm_num at this

theorem central :
    ¬ Binary.Central ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun h => by
  have := congrArg Subtype.val (h 1 1 1)
  norm_num at this

theorem functionally_complete :
    ¬ Binary.FunctionallyComplete ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Terms.not_complete (fun x => 1 ≤ x.1) (z := ⟨1, one_pos⟩) (b := ⟨1 / 2, by norm_num⟩) le_rfl
    (fun a b h _ => h.trans (le_add_of_nonneg_right b.2.le)) (by norm_num)

theorem left_regular :
    ¬ Binary.LeftRegular ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  fun h => by
  have h := h ⟨1, by norm_num⟩ ⟨2, by norm_num⟩
  have h := congrArg Subtype.val h; norm_num at h

theorem radicable :
    Binary.Radicable ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Radicable.positive

theorem rigid : ¬ Binary.Rigid ((· + ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :=
  Symmetries.not_rigid_pair (fun x => ⟨2 * x.1, mul_pos two_pos x.2⟩) (fun x => ⟨x.1 / 2, half_pos x.2⟩)
  (fun a => Subtype.ext (mul_div_cancel_left₀ a.1 two_ne_zero)) (fun a => Subtype.ext (mul_div_cancel₀ a.1 two_ne_zero))
  (fun a b => Subtype.ext (by show 2 * (a.1 + b.1) = 2 * a.1 + 2 * b.1; ring)) (a := ⟨1, one_pos⟩) fun h => by have h := congrArg Subtype.val h; norm_num at h

end binary.real_positive.add
