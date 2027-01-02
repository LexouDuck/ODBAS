import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Groups
import Odbas.Heisenberg
import Odbas.Radicable
import Odbas.Torsion
import Odbas.Towers

/-! (H₃(ℝ), ×) -/

namespace binary.heisenberg.mul
open Odbas

private noncomputable abbrev a : Heisenberg := ⟨1, 0, 0⟩
private noncomputable abbrev b : Heisenberg := ⟨0, 1, 0⟩
private noncomputable abbrev c : Heisenberg := ⟨0, 0, 1⟩
private theorem aa : a * a ≠ 1 := fun h => by
  have := congrArg Heisenberg.x h; norm_num at this
private theorem ab : a * b ≠ b * a := fun h => by
  have := congrArg Heisenberg.z h; norm_num at this
private theorem c_one : c ≠ 1 := fun h => by
  have := congrArg Heisenberg.z h; norm_num at this

theorem closed :
    Binary.Closed ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.closed

theorem well_defined :
    Binary.WellDefined ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.wellDefined

theorem associative :
    Binary.Associative ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.associative

theorem unital :
    Binary.Unital ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.unital

theorem inversible :
    Binary.Inversible ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.inversible

theorem left_cancellative :
    Binary.LeftCancellative ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.leftCancellative

theorem right_cancellative :
    Binary.RightCancellative ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.rightCancellative

theorem uniquely_regular :
    Binary.UniquelyRegular ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.uniquelyRegular

theorem left_divisible :
    Binary.LeftDivisible ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.leftDivisible

theorem right_divisible :
    Binary.RightDivisible ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.rightDivisible

theorem anticommutative :
    ¬ Binary.Anticommutative ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_anticommutative aa

theorem left_anticommutative :
    ¬ Binary.LeftAnticommutative ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_leftAnticommutative aa

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_rightAnticommutative aa

theorem unipotent :
    ¬ Binary.Unipotent ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_unipotent aa

theorem idempotent :
    ¬ Binary.Idempotent ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_idempotent aa

theorem conservative :
    ¬ Binary.Conservative ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_conservative aa

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_leftAbsorbant aa

theorem right_absorbant :
    ¬ Binary.RightAbsorbant ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_rightAbsorbant aa

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_leftZeropotent aa

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_rightZeropotent aa

theorem left_unar :
    ¬ Binary.LeftUnar ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_leftUnar aa

theorem right_unar :
    ¬ Binary.RightUnar ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_rightUnar aa

theorem left_zero :
    ¬ Binary.LeftZero ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_leftZero aa

theorem right_zero :
    ¬ Binary.RightZero ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_rightZero aa

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_leftAutodistributive aa

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_rightAutodistributive aa

theorem central :
    ¬ Binary.Central ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_central aa

theorem commutative :
    ¬ Binary.Commutative ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_commutative ab

theorem left_semimedial :
    ¬ Binary.LeftSemimedial ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_leftSemimedial ab

theorem right_semimedial :
    ¬ Binary.RightSemimedial ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_rightSemimedial ab

theorem medial :
    ¬ Binary.Medial ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Groups.not_medial ab

theorem periodic :
    ¬ Binary.Periodic ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  fun ⟨e, u, p⟩ => by
  obtain ⟨n, h⟩ := p a
  rw [Groups.only u, Groups.power_eq] at h
  have := congrArg Heisenberg.x h
  rw [Heisenberg.pow_x, mul_one, Heisenberg.one_x] at this
  exact n.succ_ne_zero (by exact_mod_cast this)

theorem centerless :
    ¬ Binary.Centerless ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Binary.not_centerless (z := c) Groups.neutral
    (fun a => by ext <;> simp [add_comm]) c_one

theorem torsion_free :
    Binary.TorsionFree ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Torsion.heisenberg

theorem simple : ¬ Binary.Simple ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Towers.not_simple_center (z := (⟨0, 0, 1⟩ : Heisenberg)) (fun a => by ext <;> simp [add_comm])
  (fun h => one_ne_zero (congrArg Heisenberg.z h)) commutative

theorem nilpotent :
    Binary.Nilpotent ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  ⟨Towers.group, 1, Groups.neutral, 2, fun a b => ⟨⟨0, 0, a.x * b.y - b.x * a.y⟩, fun d => ⟨1, rfl, by ext <;> simp [add_comm]⟩,
    by ext <;> simp [add_comm] <;> ring⟩⟩

theorem radicable :
    Binary.Radicable ((· * ·) : Odbas.Heisenberg → Odbas.Heisenberg → Odbas.Heisenberg) :=
  Radicable.heisenberg

end binary.heisenberg.mul
