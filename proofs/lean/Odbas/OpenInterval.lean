import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas.Averages
import Odbas.Generic

/-! The interval ]−1;1[, without its two ends: the speeds of all that has a mass, when 1 is the speed of
light. Without the ends, the addition of speeds always has a result, and is a group. -/

namespace Odbas.OpenInterval

/-- The numbers between −1 and 1. -/
abbrev I := {x : ℝ // -1 < x ∧ x < 1}

theorem positive {a b : ℝ} (ha : -1 < a ∧ a < 1) (hb : -1 < b ∧ b < 1) : 0 < 1 + a * b := by
  nlinarith [mul_pos (by linarith : 0 < 1 - a) (by linarith : 0 < 1 + b),
    mul_pos (by linarith : 0 < 1 + a) (by linarith : 0 < 1 - b)]
/-- (a + b) / (1 + ab) -/
noncomputable def addSpeeds (a b : I) : I := ⟨(a.1 + b.1) / (1 + a.1 * b.1), by
  have p := positive a.2 b.2
  constructor
  · rw [lt_div_iff₀ p]
    nlinarith [mul_pos (by linarith [a.2.1] : 0 < 1 + a.1) (by linarith [b.2.1] : 0 < 1 + b.1)]
  · rw [div_lt_iff₀ p]
    nlinarith [mul_pos (by linarith [a.2.2] : 0 < 1 - a.1) (by linarith [b.2.2] : 0 < 1 - b.1)]⟩
/-- a × b -/
def mul (a b : I) : I := ⟨a.1 * b.1, by
  constructor
  · nlinarith [mul_pos (by linarith [a.2.1] : 0 < 1 + a.1) (by linarith [b.2.1] : 0 < 1 + b.1),
      mul_pos (by linarith [a.2.2] : 0 < 1 - a.1) (by linarith [b.2.2] : 0 < 1 - b.1)]
  · nlinarith [mul_pos (by linarith [a.2.2] : 0 < 1 - a.1) (by linarith [b.2.1] : 0 < 1 + b.1),
      mul_pos (by linarith [a.2.1] : 0 < 1 + a.1) (by linarith [b.2.2] : 0 < 1 - b.1)]⟩
/-- (a + b) / 2 -/
noncomputable def mean (a b : I) : I :=
  ⟨(a.1 + b.1) / 2, by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩
/-- −a -/
def neg (a : I) : I := ⟨-a.1, by linarith [a.2.2], by linarith [a.2.1]⟩
/-- |a| -/
def abs (a : I) : I := ⟨|a.1|, by linarith [abs_nonneg a.1], abs_lt.mpr a.2⟩

def zero : I := ⟨0, by norm_num⟩
noncomputable def half : I := ⟨1 / 2, by norm_num⟩
noncomputable def minus : I := ⟨-1 / 2, by norm_num⟩
theorem value {a b : I} (h : a = b) : a.1 = b.1 := congrArg Subtype.val h
theorem half_ne : half ≠ zero := fun h => by have := value h; norm_num [half, zero] at this
theorem mean_mean : Averages.Mean mean Subtype.val zero half :=
  ⟨Subtype.ext, fun _ _ => rfl, half_ne.symm⟩

/-! ### The group of speeds -/

/-- The same numbers, with the addition of speeds as their +. -/
def Speed := I
noncomputable instance : Add Speed := ⟨addSpeeds⟩
instance : Zero Speed := ⟨zero⟩
instance : Neg Speed := ⟨neg⟩
noncomputable instance : AddCommGroup Speed where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := Subtype.ext <| by
    show (((a : I).1 + (b : I).1) / (1 + (a : I).1 * (b : I).1) + (c : I).1) /
        (1 + ((a : I).1 + (b : I).1) / (1 + (a : I).1 * (b : I).1) * (c : I).1) =
      ((a : I).1 + ((b : I).1 + (c : I).1) / (1 + (b : I).1 * (c : I).1)) /
        (1 + (a : I).1 * (((b : I).1 + (c : I).1) / (1 + (b : I).1 * (c : I).1)))
    have h := positive (a : I).2 (b : I).2
    have k := positive (b : I).2 (c : I).2
    have h' := positive (addSpeeds a b).2 (c : I).2
    have k' := positive (a : I).2 (addSpeeds b c).2
    simp only [addSpeeds] at h' k'
    rw [div_eq_div_iff h'.ne' k'.ne']
    field_simp
    ring
  add_comm a b := Subtype.ext <| by
    show ((a : I).1 + (b : I).1) / (1 + (a : I).1 * (b : I).1) =
      ((b : I).1 + (a : I).1) / (1 + (b : I).1 * (a : I).1)
    rw [add_comm, mul_comm]
  zero_add a := Subtype.ext <| by
    show (0 + (a : I).1) / (1 + 0 * (a : I).1) = (a : I).1
    simp
  add_zero a := Subtype.ext <| by
    show ((a : I).1 + 0) / (1 + (a : I).1 * 0) = (a : I).1
    simp
  neg_add_cancel a := Subtype.ext <| by
    show (-(a : I).1 + (a : I).1) / (1 + -(a : I).1 * (a : I).1) = 0
    simp
/-- Half the speed of light. -/
noncomputable def fast : Speed := half
theorem fast_ne : fast ≠ 0 := half_ne
/-- However many times it is added to itself, the result is positive. -/
theorem fast_positive (n : ℕ) : 0 < ((n + 1) • fast : Speed).1 := by
  induction n with
  | zero => rw [zero_add, one_nsmul]; show (0 : ℝ) < 1 / 2; norm_num
  | succ n ih =>
    rw [succ_nsmul]
    exact div_pos (add_pos ih (by norm_num [fast, half]))
      (positive ((n + 1) • fast : Speed).2 fast.2)
theorem fast_never (n : ℕ) : (n + 1) • fast ≠ 0 := fun h => by
  have := fast_positive n; rw [h] at this; exact lt_irrefl _ this
theorem fast_twice : fast + fast ≠ 0 := by have := fast_never 1; rwa [succ_nsmul, one_nsmul] at this

/-! ### × -/

theorem mul_zero' (a : I) : mul a zero = zero := Subtype.ext (mul_zero a.1)
theorem zero_mul' (a : I) : mul zero a = zero := Subtype.ext (zero_mul a.1)
theorem mul_commutative : Binary.Commutative mul := fun a b => Subtype.ext (mul_comm a.1 b.1)
theorem mul_associative : Binary.Associative mul := fun a b c => Subtype.ext (mul_assoc a.1 b.1 c.1)
theorem mul_cancel {a b c : I} (h : a ≠ zero) (k : mul a b = mul a c) : b = c :=
  Subtype.ext (mul_left_cancel₀ (fun e => h (Subtype.ext e)) (value k))
/-- Nothing gives 1/2 back, as 1 is not there. -/
theorem half_never (a : I) : mul a half ≠ half := fun h => by
  have : a.1 * (1 / 2) = 1 / 2 := value h
  linarith [a.2.2]
theorem half_never' (a : I) : mul half a ≠ half := fun h => half_never a ((mul_commutative _ _).trans h)
theorem no_neutral (e : I) : ¬ Binary.Neutral mul e := fun h => half_never e (h half).2

end Odbas.OpenInterval
