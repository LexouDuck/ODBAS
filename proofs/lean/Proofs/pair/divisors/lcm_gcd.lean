import Mathlib.Tactic.IntervalCases
import Odbas.Divisors
import Odbas.NearMisses

/-! (Div(n), lcm, gcd) -/

namespace pair.divisors.lcm_gcd
open Odbas

private theorem ne : (⊥ : Divisors 2) ≠ ⊤ := Divisors.bot_ne_top (by decide)
private abbrev two : Divisors 6 := ⟨2, by decide⟩
private abbrev three : Divisors 6 := ⟨3, by decide⟩
private theorem two_ne : two ≠ ⊥ := fun h => absurd (congrArg Subtype.val h) (by decide)
private theorem three_ne : three ≠ ⊥ := fun h => absurd (congrArg Subtype.val h) (by decide)

theorem left_distributive :
    ∀ (n : ℕ) [NeZero n], Pair.LeftDistributive (Odbas.Divisors.lcm : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) Odbas.Divisors.gcd :=
  fun _ _ => inf_sup_left (α := Divisors _)

theorem absorptive :
    ∀ (n : ℕ) [NeZero n], Pair.Absorptive (Odbas.Divisors.lcm : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) Odbas.Divisors.gcd :=
  fun _ _ => Bounded.Both.absorptive

theorem annihilating :
    ∀ (n : ℕ) [NeZero n], Pair.Annihilating (Odbas.Divisors.lcm : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) Odbas.Divisors.gcd :=
  fun _ _ => Bounded.Both.annihilating

theorem anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Pair.Anticommutative (Odbas.Divisors.lcm : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) Odbas.Divisors.gcd :=
  fun h => Bounded.Both.not_anticommutative ne (h 2)

theorem non_trivial :
    ¬ ∀ (n : ℕ) [NeZero n], Pair.NonTrivial (Odbas.Divisors.lcm : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) Odbas.Divisors.gcd :=
  fun h => Bounded.Both.not_nonTrivial (L := Divisors 1) rfl (h 1)

theorem non_trivial_except :
    ∀ (n : ℕ) [NeZero n], n ≠ 1 → Pair.NonTrivial (Odbas.Divisors.lcm : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) Odbas.Divisors.gcd :=
  fun _ _ h => Bounded.Both.nonTrivial (Divisors.bot_ne_top h)

theorem no_zero_divisors :
    ¬ ∀ (n : ℕ) [NeZero n], Pair.NoZeroDivisors (Odbas.Divisors.lcm : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) Odbas.Divisors.gcd :=
  fun h => Bounded.Both.not_noZeroDivisors (a := two) (b := three) rfl two_ne three_ne (h 6)

theorem non_zero_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Pair.NonZeroInversible (Odbas.Divisors.lcm : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) Odbas.Divisors.gcd :=
  fun h => Bounded.Both.not_nonZeroInversible (a := two) two_ne
    (fun h => absurd (congrArg Subtype.val h) (by decide)) (h 6)

theorem complemented :
    ¬ ∀ (n : ℕ) [NeZero n], Pair.Complemented (Odbas.Divisors.lcm : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) Odbas.Divisors.gcd :=
  fun h => by
  -- 2 has no complement among 1, 2 and 4
  obtain ⟨z, e, n, m, k⟩ := h 4
  obtain rfl := Bounded.only Bounded.join n
  obtain rfl := Bounded.only Bounded.meet m
  obtain ⟨⟨b, d⟩, i, j⟩ := k ⟨2, by decide⟩
  have i : Nat.lcm 2 b = 4 := congrArg Subtype.val i
  have j : Nat.gcd 2 b = 1 := congrArg Subtype.val j
  have : b ≤ 4 := Nat.le_of_dvd (by decide) d
  interval_cases b <;> first | exact absurd i (by decide) | exact absurd j (by decide)

end pair.divisors.lcm_gcd
