import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.NormNum
import Odbas.NearMisses
import Odbas.Part

/-! `a ↑↑ b`: `a ^ (a ^ (… ^ a))`, where `a` is there `b` times. -/

namespace Odbas.Tetration

/-- On the natural numbers. -/
def tower (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => a ^ tower a n

/-- On other numbers, `v` is the tower of `n` times `a`, when each of its powers is defined. `pow` says
when `a ^ b` is defined, and is `c`. -/
def Tower {S : Type*} [One S] (pow : S → S → S → Prop) (a : S) : ℕ → S → Prop
  | 0, v => v = 1
  | n + 1, v => ∃ w, Tower pow a n w ∧ pow a w v

/-- `a ↑↑ b` is defined, and is `c`: `b` is a natural number, even among other numbers. -/
def Tetration {S : Type*} [One S] [NatCast S] (pow : S → S → S → Prop) (a b c : S) : Prop :=
  ∃ n : ℕ, b = n ∧ Tower pow a n c

/-! ### On ℕ -/

theorem zero_right (a : ℕ) : tower a 0 = 1 := rfl
theorem one_left (n : ℕ) : tower 1 n = 1 := by
  cases n with
  | zero => rfl
  | succ n => exact one_pow _
theorem pos {a : ℕ} (h : a ≠ 0) (n : ℕ) : 0 < tower a n := by
  cases n with
  | zero => exact Nat.one_pos
  | succ n => exact Nat.pow_pos (Nat.pos_of_ne_zero h)
theorem ge {a : ℕ} (h : 2 ≤ a) (n : ℕ) : a ≤ tower a (n + 1) :=
  Nat.le_self_pow (pos (by omega) n).ne' a
theorem only_zero {a n : ℕ} (h : tower (a + 2) n = 1) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n => have := ge (a := a + 2) (by omega) n; omega
theorem only_one {n : ℕ} (h : tower 2 n = 2) : n = 1 := by
  match n, h with
  | 1, _ => rfl
  | n + 2, h =>
    have : 2 ^ tower 2 (n + 1) = 2 ^ 1 := h
    have := Nat.pow_right_injective (le_refl 2) this
    have := ge (le_refl 2) n
    omega
theorem mono {a b : ℕ} (h : a ≠ 0) (l : a ≤ b) (n : ℕ) : tower a n ≤ tower b n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (Nat.pow_le_pow_left l _).trans (Nat.pow_le_pow_right (by omega) ih)
theorem strictMono {a b : ℕ} (h : a ≠ 0) (l : a < b) (n : ℕ) : tower a (n + 1) < tower b (n + 1) :=
  (Nat.pow_lt_pow_left l (pos h n).ne').trans_le (Nat.pow_le_pow_right (by omega) (mono h l.le n))
theorem injective {a b n : ℕ} (n0 : n ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (h : tower a n = tower b n) : a = b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0
  rcases lt_trichotomy a b with l | l | l
  · exact absurd h (strictMono ha l n).ne
  · exact l
  · exact absurd h (strictMono hb l n).ne'

/-! ### On ℤ, ℚ, ℝ and ℂ -/

/-- What is needed of the powers. -/
structure Powers {S : Type*} [Ring S] (pow : S → S → S → Prop) : Prop where
  same (m n : ℕ) (c : S) : pow m n c ↔ c = (m ^ n : ℕ)
  func {a b c d : S} : pow a b c → pow a b d → c = d
  one (a : S) : pow a 1 a
  one_left {b c : S} : pow 1 b c → c = 1
  zero {a c : S} : pow a 0 c → c = 1

namespace Powers
open Partial
variable {S : Type*} [Ring S] [CharZero S] {pow : S → S → S → Prop} (p : Powers pow)
include p

theorem towers (m n : ℕ) (c : S) : Tower pow m n c ↔ c = (tower m n : ℕ) := by
  induction n generalizing c with
  | zero => exact ⟨fun h => h.trans Nat.cast_one.symm, fun h => h.trans Nat.cast_one⟩
  | succ n ih =>
    constructor
    · rintro ⟨w, h, k⟩; rw [(ih w).mp h] at k; exact (p.same _ _ _).mp k
    · intro h; exact ⟨_, (ih _).mpr rfl, (p.same _ _ _).mpr h⟩
theorem part : Part.Among (Tetration pow) tower (Nat.cast : ℕ → S) where
  injective h := Nat.cast_injective h
  same m n c := by
    constructor
    · rintro ⟨k, e, h⟩; obtain rfl := Nat.cast_injective e; exact (p.towers _ _ _).mp h
    · intro h; exact ⟨n, rfl, (p.towers _ _ _).mpr h⟩
theorem at' {m n : ℕ} {c : S} (h : Tetration pow m n c) : c = (tower m n : ℕ) := (p.part.same _ _ _).mp h
omit p in
/-- −1 is not a number of times. -/
theorem no (a c : S) : ¬ Tetration pow a (-1) c := fun ⟨n, e, _⟩ => by
  have : ((n + 1 : ℕ) : S) = 0 := by push_cast; rw [← e, neg_add_cancel]
  exact n.succ_ne_zero (by exact_mod_cast this)
theorem unique {a c d : S} : ∀ {n : ℕ}, Tower pow a n c → Tower pow a n d → c = d
  | 0, h, k => h.trans k.symm
  | _ + 1, ⟨_, h, h'⟩, ⟨_, k, k'⟩ => by obtain rfl := unique h k; exact p.func h' k'
theorem wellDefined : WellDefined (Tetration pow) := by
  rintro a b _ _ x y rfl rfl ⟨n, e, h⟩ ⟨m, f, k⟩
  obtain rfl : n = m := by exact_mod_cast e.symm.trans f
  exact p.unique h k
omit p in
theorem at_zero {a c : S} (h : Tetration pow a 0 c) : c = 1 := by
  obtain ⟨n, e, h⟩ := h
  obtain rfl : 0 = n := by exact_mod_cast e
  exact h
theorem from_one {b c : S} (h : Tetration pow 1 b c) : c = 1 := by
  obtain ⟨n, _, h⟩ := h
  cases n with
  | zero => exact h
  | succ n => obtain ⟨_, _, h⟩ := h; exact p.one_left h
theorem at_one (a : S) : Tetration pow a 1 a := ⟨1, Nat.cast_one.symm, 1, rfl, p.one a⟩
theorem only_right {e : S} (h : Tetration pow 2 e 2) : e = 1 := by
  obtain ⟨n, rfl, h⟩ := h
  have : (2 : ℕ) = tower 2 n := by exact_mod_cast (p.towers 2 n 2).mp (by exact_mod_cast h)
  rw [only_one this.symm, Nat.cast_one]
theorem rightUnital : RightUnital (Tetration pow) := ⟨1, p.at_one, fun _ h => p.only_right (h 2)⟩
omit p in
theorem no_left (e : S) : ¬ ∀ a, Tetration pow e a a := fun h => zero_ne_one (at_zero (h 0))
omit p in
theorem no_neutral (e : S) : ¬ Neutral (Tetration pow) e := fun h => no_left e fun a => (h a).2
omit p in
theorem not_leftUnital : ¬ LeftUnital (Tetration pow) := fun ⟨e, h, _⟩ => no_left e h
theorem not_weaklyInversible : ¬ WeaklyInversible (Tetration pow) := fun ⟨e, h, i⟩ => by
  rcases h with h | h
  · exact no_left e h
  · obtain rfl := p.only_right (h 2)
    obtain ⟨b, ⟨n, rfl, h1⟩, h2⟩ := i ((3 : ℕ) : S)
    have h1 : 1 = tower 3 n := by exact_mod_cast (p.towers 3 n 1).mp h1
    obtain rfl := only_zero h1.symm
    exact absurd (p.at' h2) (by exact_mod_cast (by decide : 1 ≠ tower 0 3))
omit p in
theorem not_regular : ¬ Regular (Tetration pow) := fun h => by
  obtain ⟨x, y, _, h⟩ := h 0; exact zero_ne_one (at_zero h)
omit p in
theorem not_uniquelyRegular : ¬ UniquelyRegular (Tetration pow) := fun h => by
  obtain ⟨x, ⟨⟨y, _, h⟩, _⟩, _⟩ := h 0; exact zero_ne_one (at_zero h)
theorem not_rightAbsorbant : ¬ RightAbsorbant (Tetration pow) := fun ⟨z, h⟩ => by
  obtain rfl := p.from_one (h 1)
  have := p.wellDefined _ _ _ _ _ _ rfl rfl (h 2) (p.at_one 2)
  exact OfNat.one_ne_ofNat 2 this
theorem not_absorbant : ¬ Absorbant (Tetration pow) := fun ⟨z, h⟩ => p.not_rightAbsorbant ⟨z, fun a => (h a).1⟩
omit p in
theorem not_leftAbsorbant : ¬ LeftAbsorbant (Tetration pow) := fun ⟨z, h⟩ => no z z (h (-1))
theorem leftAbsorbant : WhereDefined.LeftAbsorbant (Tetration pow) :=
  ⟨1, ⟨1, 1, p.at_one 1⟩, fun _ _ h => p.from_one h⟩
omit p in
theorem not_leftDivisible : ¬ LeftDivisible (Tetration pow) := fun h => by
  obtain ⟨x, h, _⟩ := h 0 0; exact zero_ne_one (at_zero h)
theorem not_rightDivisible : ¬ RightDivisible (Tetration pow) := fun h => by
  obtain ⟨x, h, _⟩ := h 1 0; exact zero_ne_one (p.from_one h)
end Powers

end Odbas.Tetration
