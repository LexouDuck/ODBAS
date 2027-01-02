import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Odbas.Groups
import Odbas.Prufer
import Odbas.Radicable
import Odbas.Towers

/-! (ℤ(p^∞), ×) -/

namespace binary.prufer.mul
open Odbas

private noncomputable def i : Prufer 2 := ⟨Units.mk0 Complex.I Complex.I_ne_zero, 2, by
  ext; push_cast; simp [Complex.I_pow_four]⟩
private theorem ii : i * i ≠ 1 := fun h => by
  have : Complex.I * Complex.I = 1 := congrArg (fun z => z.1.val) h
  rw [Complex.I_mul_I] at this; norm_num at this

theorem closed :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Closed ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun _ _ => Groups.closed

theorem well_defined :
    ∀ (p : ℕ) [Fact p.Prime], Binary.WellDefined ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun _ _ => Groups.wellDefined

theorem associative :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Associative ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun _ _ => Groups.associative

theorem unital :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Unital ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun _ _ => Groups.unital

theorem inversible :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Inversible ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun _ _ => Groups.inversible

theorem left_cancellative :
    ∀ (p : ℕ) [Fact p.Prime], Binary.LeftCancellative ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun _ _ => Groups.leftCancellative

theorem right_cancellative :
    ∀ (p : ℕ) [Fact p.Prime], Binary.RightCancellative ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun _ _ => Groups.rightCancellative

theorem uniquely_regular :
    ∀ (p : ℕ) [Fact p.Prime], Binary.UniquelyRegular ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun _ _ => Groups.uniquelyRegular

theorem left_divisible :
    ∀ (p : ℕ) [Fact p.Prime], Binary.LeftDivisible ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun _ _ => Groups.leftDivisible

theorem right_divisible :
    ∀ (p : ℕ) [Fact p.Prime], Binary.RightDivisible ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun _ _ => Groups.rightDivisible

theorem anticommutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Anticommutative ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => Groups.not_anticommutative ii (h 2)

theorem left_anticommutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftAnticommutative ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => Groups.not_leftAnticommutative ii (h 2)

theorem right_anticommutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.RightAnticommutative ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => Groups.not_rightAnticommutative ii (h 2)

theorem unipotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Unipotent ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => Groups.not_unipotent ii (h 2)

theorem idempotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Idempotent ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => Groups.not_idempotent ii (h 2)

theorem conservative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Conservative ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => Groups.not_conservative ii (h 2)

theorem left_absorbant :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftAbsorbant ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => Groups.not_leftAbsorbant ii (h 2)

theorem right_absorbant :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.RightAbsorbant ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => Groups.not_rightAbsorbant ii (h 2)

theorem left_zeropotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftZeropotent ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => Groups.not_leftZeropotent ii (h 2)

theorem right_zeropotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.RightZeropotent ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => Groups.not_rightZeropotent ii (h 2)

theorem left_unar :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftUnar ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => Groups.not_leftUnar ii (h 2)

theorem right_unar :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.RightUnar ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => Groups.not_rightUnar ii (h 2)

theorem left_zero :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftZero ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => Groups.not_leftZero ii (h 2)

theorem right_zero :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.RightZero ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => Groups.not_rightZero ii (h 2)

theorem left_autodistributive :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftAutodistributive ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => Groups.not_leftAutodistributive ii (h 2)

theorem right_autodistributive :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.RightAutodistributive ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => Groups.not_rightAutodistributive ii (h 2)

theorem central :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Central ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => Groups.not_central ii (h 2)

theorem commutative :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Commutative ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun _ _ => mul_comm

theorem medial :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Medial ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun _ _ => Groups.medial

theorem periodic :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Periodic ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun p _ => ⟨1, Groups.neutral, fun ⟨z, k, h⟩ => ⟨p ^ k - 1, by
    have : 0 < p ^ k := pow_pos (Fact.out (p := p.Prime)).pos k
    rw [Groups.power_eq, Nat.sub_add_cancel this]; exact Subtype.ext h⟩⟩

theorem centerless :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Centerless ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun h => Binary.not_centerless Groups.neutral (mul_comm i) (Groups.ne_one ii) (h 2)

theorem simple :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Binary.Simple ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun p _ => by
  have root (k : ℕ) : ∃ z : Prufer p, z ^ p ^ k = 1 ∧ ∀ l, l < k → z ^ p ^ l ≠ 1 := by
    have h := Complex.isPrimitiveRoot_exp (p ^ k) (pow_ne_zero k (Fact.out (p := p.Prime)).ne_zero)
    have h := h.isUnit_unit (pow_ne_zero k (Fact.out (p := p.Prime)).ne_zero)
    refine ⟨⟨_, k, h.pow_eq_one⟩, Subtype.ext h.pow_eq_one, fun l m e => ?_⟩
    have := h.dvd_of_pow_eq_one _ (congrArg Subtype.val e)
    exact absurd ((Nat.pow_dvd_pow_iff_le_right (Fact.out (p := p.Prime)).one_lt).mp this) (not_le.mpr m)
  obtain ⟨a, h, k⟩ := root 1
  obtain ⟨b, _, m⟩ := root 2
  rw [pow_one] at h
  have m := m 1 one_lt_two; rw [pow_one] at m
  exact Towers.not_simple_pow p h (fun e => k 0 zero_lt_one (by rw [e, one_pow])) m

theorem radicable :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Radicable ((· * ·) : Odbas.Prufer p → Odbas.Prufer p → Odbas.Prufer p) :=
  fun p _ => Radicable.prufer p

end binary.prufer.mul
