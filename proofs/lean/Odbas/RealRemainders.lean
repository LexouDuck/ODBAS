import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Remainders

/-! The remainders for numbers that are not whole: what is left of a when multiples of b are taken
away. The two differ in its sign: that of a for `rem`, and never negative for `mod`. -/

namespace Odbas.Remainders
open Partial
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev mod (a b c : K) : Prop := 0 ≤ c ∧ c < |b| ∧ ∃ q : ℤ, a = q * b + c
abbrev rem (a b c : K) : Prop := 0 ≤ a * c ∧ |c| < |b| ∧ ∃ q : ℤ, a = q * b + c

/-- Two remainders that are close enough are the same. -/
theorem same {b c d : K} {q r : ℤ} (h : (q : K) * b + c = r * b + d) (l : |d - c| < |b|) :
    c = d := by
  by_contra n
  have e : ((q - r : ℤ) : K) * b = d - c := by push_cast; linear_combination h
  have qr : q - r ≠ 0 := fun z => n (by rw [z, Int.cast_zero, zero_mul] at e; linarith)
  have one : (1 : K) ≤ |((q - r : ℤ) : K)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs qr
  rw [← e, abs_mul] at l
  nlinarith [abs_nonneg b]

theorem mod_unique {a b c d : K} (h : mod a b c) (g : mod a b d) : c = d := by
  obtain ⟨h0, h1, q, hq⟩ := h
  obtain ⟨g0, g1, r, hr⟩ := g
  exact same (hq.symm.trans hr) (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)
theorem rem_unique {a b c d : K} (h : rem a b c) (g : rem a b d) : c = d := by
  obtain ⟨h0, h1, q, hq⟩ := h
  obtain ⟨g0, g1, r, hr⟩ := g
  rw [abs_lt] at h1 g1
  rcases lt_trichotomy a 0 with a0 | a0 | a0
  · have c0 : c ≤ 0 := by nlinarith
    have d0 : d ≤ 0 := by nlinarith
    exact same (hq.symm.trans hr) (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)
  · -- 0 is itself a remainder
    subst a0
    have z : ∀ {e : K} {k : ℤ}, (0 : K) = k * b + e → |e| < |b| → e = 0 := fun {e k} he l =>
      (same (b := b) (q := 0) (r := k) (c := 0) (d := e) (by push_cast; linarith) (by simpa using l)).symm
    rw [z hq (abs_lt.mpr h1), z hr (abs_lt.mpr g1)]
  · have c0 : 0 ≤ c := by nlinarith
    have d0 : 0 ≤ d := by nlinarith
    exact same (hq.symm.trans hr) (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)

theorem mod_iff {a b d : K} (g : mod a b d) (c : K) : mod a b c ↔ c = d :=
  ⟨fun h => mod_unique h g, fun h => h ▸ g⟩
theorem rem_iff {a b d : K} (g : rem a b d) (c : K) : rem a b c ↔ c = d :=
  ⟨fun h => rem_unique h g, fun h => h ▸ g⟩

theorem mod_small : Small (mod : K → K → K → Prop) where
  distinct := by norm_num
  no a c h := by obtain ⟨h0, h1, _⟩ := h; rw [abs_zero] at h1; linarith
  zero b c h := mod_unique h ⟨le_rfl, h.1.trans_lt h.2.1, 0, by simp⟩
  self a c h := mod_unique h ⟨le_rfl, h.1.trans_lt h.2.1, 1, by simp⟩
  zero_one := mod_iff ⟨by norm_num, by norm_num, 0, by norm_num⟩
  zero_two := mod_iff ⟨by norm_num, by norm_num, 0, by norm_num⟩
  one_one := mod_iff ⟨by norm_num, by norm_num, 1, by norm_num⟩
  one_two := mod_iff ⟨by norm_num, by norm_num, 0, by norm_num⟩
  two_one := mod_iff ⟨by norm_num, by norm_num, 2, by norm_num⟩
  two_two := mod_iff ⟨by norm_num, by norm_num, 1, by norm_num⟩

theorem rem_small : Small (rem : K → K → K → Prop) where
  distinct := by norm_num
  no a c h := by obtain ⟨_, h1, _⟩ := h; rw [abs_zero] at h1; linarith [abs_nonneg c]
  zero b c h := rem_unique h ⟨by simp, by simpa using (abs_nonneg c).trans_lt h.2.1, 0, by simp⟩
  self a c h := rem_unique h ⟨by simp, by simpa using (abs_nonneg c).trans_lt h.2.1, 1, by simp⟩
  zero_one := rem_iff ⟨by norm_num, by norm_num, 0, by norm_num⟩
  zero_two := rem_iff ⟨by norm_num, by norm_num, 0, by norm_num⟩
  one_one := rem_iff ⟨by norm_num, by norm_num, 1, by norm_num⟩
  one_two := rem_iff ⟨by norm_num, by norm_num, 0, by norm_num⟩
  two_one := rem_iff ⟨by norm_num, by norm_num, 2, by norm_num⟩
  two_two := rem_iff ⟨by norm_num, by norm_num, 1, by norm_num⟩

section
variable [FloorRing K]
theorem mod_exists (a : K) {b : K} (h : b ≠ 0) : ∃ c, mod a b c := by
  have p : 0 < |b| := abs_pos.mpr h
  refine ⟨a - ⌊a / |b|⌋ * |b|, ?_, ?_, ?_⟩
  · have := Int.floor_le (a / |b|); rw [le_div_iff₀ p] at this; linarith
  · have := Int.lt_floor_add_one (a / |b|); rw [div_lt_iff₀ p] at this; linarith
  · rcases abs_choice b with e | e
    · exact ⟨⌊a / |b|⌋, by rw [e]; ring⟩
    · exact ⟨-⌊a / |b|⌋, by rw [e]; push_cast; ring⟩
theorem mod_closed : Partial.Except.Closed (mod : K → K → K → Prop) 0 := fun a _ _ h => mod_exists a h
theorem rem_closed : Partial.Except.Closed (rem : K → K → K → Prop) 0 := fun a b _ h => by
  rcases le_total 0 a with p | p
  · obtain ⟨c, c0, c1, q⟩ := mod_exists a h
    exact ⟨c, mul_nonneg p c0, by rwa [abs_of_nonneg c0], q⟩
  · obtain ⟨c, c0, c1, q, e⟩ := mod_exists (-a) h
    exact ⟨-c, by nlinarith, by rwa [abs_neg, abs_of_nonneg c0], -q, by push_cast; linarith⟩
end


end Odbas.Remainders
