import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.LeftRegular
import Odbas.Radicable
import Odbas.Symmetries
import Proofs.binary.nat.gcd

/-! (ℤ, gcd) -/

namespace binary.int.gcd
open Odbas

/-- No result is below 0, so nothing leads to −1. -/
private theorem never {a b : Int} : ((Int.gcd a b : Nat) : Int) ≠ -1 := by omega

theorem well_defined : Binary.WellDefined (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun _ _ _ _ h k => by rw [h, k]

theorem closed : Binary.Closed (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun _ _ => ⟨_, rfl⟩

theorem unital : ¬ Binary.Unital (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun ⟨_, h, _⟩ => never (h (-1)).1

theorem left_unital : ¬ Binary.LeftUnital (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun ⟨_, h, _⟩ => never (h (-1))

theorem right_unital : ¬ Binary.RightUnital (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun ⟨_, h, _⟩ => never (h (-1))

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun ⟨_, h, _⟩ => h.elim (fun h => never (h (-1))) fun h => never (h (-1))

theorem regular : ¬ Binary.Regular (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun h => (h (-1)).elim fun _ h => never h

theorem left_cancellative :
    ¬ Binary.LeftCancellative (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun h => absurd (h 1 0 1) (by decide)

theorem right_cancellative :
    ¬ Binary.RightCancellative (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun h => absurd (h 1 0 1) (by decide)

theorem associative : Binary.Associative (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun a b c =>
  congrArg Int.ofNat (nat.gcd.associative a.natAbs b.natAbs c.natAbs)

theorem flexible : Binary.Flexible (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun a b =>
  congrArg Int.ofNat (nat.gcd.flexible a.natAbs b.natAbs)

theorem commutative : Binary.Commutative (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun a b =>
  congrArg Int.ofNat (nat.gcd.commutative a.natAbs b.natAbs)

theorem absorbant : Binary.Absorbant (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  ⟨1, fun a => ⟨congrArg Int.ofNat (Nat.gcd_one_right a.natAbs),
  congrArg Int.ofNat (Nat.gcd_one_left a.natAbs)⟩⟩

theorem idempotent : ¬ Binary.Idempotent (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun h => absurd (h (-1)) (by decide)

theorem conservative : ¬ Binary.Conservative (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun h => absurd (h (-1) (-1)) (by decide)

theorem unipotent : ¬ Binary.Unipotent (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun h => absurd (h 0 1) (by decide)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun h => absurd (h 0 1) (by decide)

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun h => absurd (h 0 1) (by decide)

theorem left_unar : ¬ Binary.LeftUnar (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun h => absurd (h 0 0 1) (by decide)

theorem right_unar : ¬ Binary.RightUnar (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun h => absurd (h 0 0 1) (by decide)

theorem left_zero : ¬ Binary.LeftZero (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun h => absurd (h 0 1) (by decide)

theorem right_zero : ¬ Binary.RightZero (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun h => absurd (h 1 0) (by decide)

theorem left_autodistributive :
    Binary.LeftAutodistributive (fun a b => (Int.gcd a b : Int) : Int → Int → Int) := fun a b c =>
  congrArg Int.ofNat (nat.gcd.left_autodistributive a.natAbs b.natAbs c.natAbs)

theorem right_autodistributive :
    Binary.RightAutodistributive (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun a b c =>
  congrArg Int.ofNat (nat.gcd.right_autodistributive a.natAbs b.natAbs c.natAbs)

theorem moufang : Binary.Moufang (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun a b c =>
  congrArg Int.ofNat (nat.gcd.moufang a.natAbs b.natAbs c.natAbs)

theorem left_alternative :
    Binary.LeftAlternative (fun a b => (Int.gcd a b : Int) : Int → Int → Int) := fun a b =>
  congrArg Int.ofNat (nat.gcd.left_alternative a.natAbs b.natAbs)

theorem right_alternative :
    Binary.RightAlternative (fun a b => (Int.gcd a b : Int) : Int → Int → Int) := fun a b =>
  congrArg Int.ofNat (nat.gcd.right_alternative a.natAbs b.natAbs)

theorem left_semimedial :
    Binary.LeftSemimedial (fun a b => (Int.gcd a b : Int) : Int → Int → Int) := fun a b c =>
  congrArg Int.ofNat (nat.gcd.left_semimedial a.natAbs b.natAbs c.natAbs)

theorem right_semimedial :
    Binary.RightSemimedial (fun a b => (Int.gcd a b : Int) : Int → Int → Int) := fun a b c =>
  congrArg Int.ofNat (nat.gcd.right_semimedial a.natAbs b.natAbs c.natAbs)

theorem medial : Binary.Medial (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun a b c d =>
  congrArg Int.ofNat (nat.gcd.medial a.natAbs b.natAbs c.natAbs d.natAbs)

theorem jordan_identity :
    Binary.JordanIdentity (fun a b => (Int.gcd a b : Int) : Int → Int → Int) := fun a b =>
  congrArg Int.ofNat (nat.gcd.jordan_identity a.natAbs b.natAbs)

theorem central : ¬ Binary.Central (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun h => absurd (h 0 0 1) (by decide)

theorem left_divisible :
    ¬ Binary.LeftDivisible (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun h => (h 0 (-1)).elim fun _ h => never h.1

theorem right_divisible :
    ¬ Binary.RightDivisible (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun h => (h 0 (-1)).elim fun _ h => never h.1

theorem left_regular : Binary.LeftRegular (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  fun a b => by
  show ((Nat.gcd (Int.natAbs ((Nat.gcd a.natAbs b.natAbs : Nat) : Int)) a.natAbs : Nat) : Int) = ((Nat.gcd a.natAbs b.natAbs : Nat) : Int)
  rw [Int.natAbs_natCast, Nat.gcd_comm, ← Nat.gcd_assoc, Nat.gcd_self]

theorem radicable : ¬ Binary.Radicable (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  Radicable.not_square (a := -1) fun x h => by
    have h : ((Int.gcd x x : Nat) : Int) = -1 := h
    omega

private def turned (a : Int) : Int := a.sign * Symmetries.swap a.natAbs
private theorem turned_abs (a : Int) : (turned a).natAbs = Symmetries.swap a.natAbs := by
  by_cases h : a = 0
  · rw [h]; rfl
  · rw [turned, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero h, Nat.one_mul, Int.natAbs_natCast]
private theorem turned_nat (n : Nat) : turned n = Symmetries.swap n := by
  by_cases h : n = 0
  · rw [h]; rfl
  · rw [turned, Int.sign_natCast_of_ne_zero h, Int.one_mul, Int.natAbs_natCast]
private theorem turned_turned (a : Int) : turned (turned a) = a := by
  by_cases h : a = 0
  · rw [h]; rfl
  have p : (Symmetries.swap a.natAbs : Int) ≠ 0 := by exact_mod_cast Symmetries.swap_ne (Int.natAbs_ne_zero.mpr h)
  have s : (turned a).sign = a.sign := by
    rw [turned, Int.sign_mul, Int.sign_sign, Int.sign_natCast_of_ne_zero (by exact_mod_cast p), Int.mul_one]
  rw [turned, s, turned_abs, Symmetries.swap_swap, Int.sign_mul_natAbs]

theorem rigid : ¬ Binary.Rigid (fun a b => (Int.gcd a b : Int) : Int → Int → Int) :=
  Symmetries.not_rigid turned turned_turned (fun a b => by
    show turned ((Int.gcd a b : Nat) : Int) = ((Int.gcd (turned a) (turned b) : Nat) : Int)
    rw [turned_nat, Int.gcd, Int.gcd, turned_abs, turned_abs, Symmetries.swap_gcd]) (a := 2) (by rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, turned_nat, Symmetries.swap_two]; decide)

end binary.int.gcd
