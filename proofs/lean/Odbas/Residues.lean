import Mathlib.Data.ZMod.Basic
import Odbas.Binary

/-! gcd, lcm, min and max on ℤ/nℤ, which has none of its own: they are those of the remainders
0, …, n−1, reduced modulo n again. -/

namespace Odbas.Residues
set_option linter.unusedSectionVars false
open Binary

/-- Applies an operation on ℕ to the remainders 0, …, n−1 of its operands. -/
abbrev lift {n : ℕ} (f : ℕ → ℕ → ℕ) (a b : ZMod n) : ZMod n := (f a.val b.val : ℕ)

variable {n : ℕ} [NeZero n] {f : ℕ → ℕ → ℕ}

theorem closed : Closed (lift f : ZMod n → ZMod n → ZMod n) := fun _ _ => ⟨_, rfl⟩
theorem wellDefined : WellDefined (lift f : ZMod n → ZMod n → ZMod n) := by
  rintro a b c d rfl rfl; rfl
theorem commutative (h : ∀ a b, f a b = f b a) :
    Commutative (lift f : ZMod n → ZMod n → ZMod n) := fun a b => by simp only [lift, h a.val]
theorem idempotent (h : ∀ a, f a a = a) :
    Idempotent (lift f : ZMod n → ZMod n → ZMod n) := fun a => by simp [lift, h]
theorem conservative (h : ∀ a b, f a b = a ∨ f a b = b) :
    Conservative (lift f : ZMod n → ZMod n → ZMod n) := fun a b => by
  rcases h a.val b.val with e | e <;> simp [lift, e]
/-- When the result needs no reduction, which is true of gcd, min and max but not of lcm. -/
theorem associative (h : ∀ a b c, f (f a b) c = f a (f b c)) (l : ∀ a b, a < n → b < n → f a b < n) :
    Associative (lift f : ZMod n → ZMod n → ZMod n) := fun a b c => by
  simp only [lift]
  rw [ZMod.val_cast_of_lt (l _ _ a.val_lt b.val_lt), ZMod.val_cast_of_lt (l _ _ b.val_lt c.val_lt), h]

theorem gcd_lt (a b : ℕ) (ha : a < n) (hb : b < n) : a.gcd b < n := by
  rcases a.eq_zero_or_pos with rfl | p
  · simpa using hb
  · exact (Nat.gcd_le_left b p).trans_lt ha
theorem min_lt (a b : ℕ) (ha : a < n) (_ : b < n) : min a b < n := (min_le_left a b).trans_lt ha
theorem max_lt (a b : ℕ) (ha : a < n) (hb : b < n) : max a b < n := Nat.max_lt.mpr ⟨ha, hb⟩

/-- What is neutral, or absorbing, among the remainders is so in ℤ/nℤ. -/
theorem rightUnital (e : ℕ) (he : e < n) (h : ∀ a < n, f a e = a) (h' : ∀ a < n, f e a = a) :
    RightUnital (lift f : ZMod n → ZMod n → ZMod n) := by
  refine ⟨(e : ZMod n), fun a => ?_, fun y hy => ?_⟩
  · simp [lift, ZMod.val_cast_of_lt he, h _ a.val_lt]
  · have := hy (e : ZMod n)
    simpa [lift, ZMod.val_cast_of_lt he, h' _ y.val_lt] using this
theorem rightAbsorbant (z : ℕ) (hz : z < n) (h : ∀ a < n, f a z = z) :
    RightAbsorbant (lift f : ZMod n → ZMod n → ZMod n) :=
  ⟨(z : ZMod n), fun a => by simp [lift, ZMod.val_cast_of_lt hz, h _ a.val_lt]⟩

theorem one_val (h : 1 < n) : (1 : ZMod n).val = 1 := by
  have := ZMod.val_cast_of_lt h; rwa [Nat.cast_one] at this
theorem gcd_absorbant : Absorbant (lift Nat.gcd : ZMod n → ZMod n → ZMod n) := by
  rcases Nat.lt_or_ge 1 n with h | h
  · exact ⟨1, fun a => by simp [lift, one_val h]⟩
  · obtain rfl : n = 1 := le_antisymm h (NeZero.pos n)
    exact ⟨0, fun a => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
/-- It is 0 only for two zeros. -/
theorem gcd_zero (a b : ZMod n) (h : lift Nat.gcd a b = 0) : a = 0 ∧ b = 0 := by
  have d := (ZMod.natCast_eq_zero_iff _ _).mp h
  have g := Nat.eq_zero_of_dvd_of_lt d (gcd_lt _ _ (ZMod.val_lt a) (ZMod.val_lt b))
  obtain ⟨x, y⟩ := Nat.gcd_eq_zero_iff.mp g
  exact ⟨(ZMod.val_eq_zero a).mp x, (ZMod.val_eq_zero b).mp y⟩
theorem lcm_unital : Unital (lift Nat.lcm : ZMod n → ZMod n → ZMod n) := by
  rcases Nat.lt_or_ge 1 n with h | h
  · refine ⟨1, fun a => by simp [lift, one_val h], fun y hy => ?_⟩
    simpa [lift, one_val h] using (hy 1).2
  · obtain rfl : n = 1 := le_antisymm h (NeZero.pos n)
    exact ⟨0, fun a => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun y _ => Subsingleton.elim _ _⟩

end Odbas.Residues
