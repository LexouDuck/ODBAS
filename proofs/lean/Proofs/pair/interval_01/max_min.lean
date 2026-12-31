import Odbas.Lattices
import Odbas.UnitInterval

/-! ([0;1], max, min) -/

namespace pair.interval_01.max_min
open Odbas Odbas.UnitInterval

private instance : BoundedOrder I where
  top := one
  le_top a := a.2.2
  bot := zero
  bot_le a := a.2.1

theorem left_distributive :
    Pair.LeftDistributive (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) min :=
  Lattices.distributive

theorem absorptive :
    Pair.Absorptive (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) min :=
  Bounded.Both.absorptive

theorem annihilating :
    Pair.Annihilating (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) min :=
  Bounded.Both.annihilating

theorem anticommutative :
    ¬ Pair.Anticommutative (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) min :=
  Bounded.Both.not_anticommutative ne

theorem non_trivial :
    Pair.NonTrivial (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) min :=
  Bounded.Both.nonTrivial ne

theorem no_zero_divisors :
    Pair.NoZeroDivisors (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) min :=
  ⟨zero, max_bounded.neutral, fun a b h =>
  (min_choice a b).imp (fun k => k.symm.trans h) fun k => k.symm.trans h⟩

theorem non_zero_inversible :
    ¬ Pair.NonZeroInversible (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) min :=
  Bounded.Both.not_nonZeroInversible (a := half) half_ne_zero
  fun h => by have : (1 : ℝ) / 2 = 1 := congrArg Subtype.val h; norm_num at this

theorem complemented :
    ¬ Pair.Complemented (max : {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1}) min :=
  fun ⟨z, e, n, m, k⟩ => by
  obtain rfl := Bounded.only max_bounded n
  obtain rfl := Bounded.only min_bounded m
  obtain ⟨b, h, k⟩ := k half
  -- b is both 1 and 0
  have h1 : b = one := (max_choice half b).elim
    (fun e => absurd (congrArg Subtype.val (e.symm.trans h)) (by norm_num [half, one])) fun e => e.symm.trans h
  have h0 : b = zero := (min_choice half b).elim
    (fun e => absurd (e.symm.trans k) half_ne_zero) fun e => e.symm.trans k
  exact ne (h0.symm.trans h1)

end pair.interval_01.max_min
