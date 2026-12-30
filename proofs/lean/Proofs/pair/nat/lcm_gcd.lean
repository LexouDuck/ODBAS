import Mathlib.Data.Nat.Factorization.Basic
import Odbas

/-! (ℕ, lcm, gcd) -/

namespace pair.nat.lcm_gcd
open Odbas Odbas.Pair


theorem absorptive : Absorptive Nat.lcm Nat.gcd :=
  fun a b => ⟨Nat.lcm_eq_left (Nat.gcd_dvd_left a b), Nat.gcd_eq_left (Nat.dvd_lcm_left a b)⟩

theorem annihilating : Annihilating Nat.lcm Nat.gcd :=
  ⟨1, fun a => ⟨⟨Nat.lcm_one_left a, Nat.lcm_one_right a⟩, Nat.gcd_one_left a, Nat.gcd_one_right a⟩⟩

theorem left_distributive : Pair.LeftDistributive Nat.lcm Nat.gcd := fun a b c => by
  show Nat.gcd a (Nat.lcm b c) = Nat.lcm (Nat.gcd a b) (Nat.gcd a c)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [Nat.lcm_eq_left (Nat.gcd_dvd_left a c)]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [Nat.lcm_eq_right (Nat.gcd_dvd_left a b)]
  -- for each prime, gcd and lcm are the min and the max of its exponents
  have ab := Nat.gcd_ne_zero_left (n := b) ha.ne'
  have ac := Nat.gcd_ne_zero_left (n := c) ha.ne'
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left ha.ne') (Nat.lcm_ne_zero ab ac)
  intro p
  rw [Nat.factorization_gcd ha.ne' (Nat.lcm_ne_zero hb.ne' hc.ne'), Nat.factorization_lcm hb.ne' hc.ne',
    Nat.factorization_lcm ab ac, Nat.factorization_gcd ha.ne' hb.ne', Nat.factorization_gcd ha.ne' hc.ne']
  simp [min_max_distrib_left]

theorem anticommutative : ¬ Pair.Anticommutative Nat.lcm Nat.gcd := fun ⟨z, h, g⟩ => by
  have h1 : Nat.lcm z 1 = 1 := (h 1).2
  have h2 : Nat.lcm (Nat.gcd 2 2) (Nat.gcd 2 2) = z := g 2 2
  subst h2; exact absurd h1 (by decide)

theorem non_trivial : Pair.NonTrivial Nat.lcm Nat.gcd :=
  ⟨1, 0, fun a => ⟨Nat.lcm_one_right a, Nat.lcm_one_left a⟩, fun a => ⟨Nat.gcd_zero_right a, Nat.gcd_zero_left a⟩, by decide⟩

theorem no_zero_divisors : ¬ Pair.NoZeroDivisors Nat.lcm Nat.gcd := fun ⟨z, h, g⟩ => by
  obtain rfl : z = 1 := (Nat.lcm_one_right z).symm.trans (h 1).2
  exact absurd (g 2 3 (by decide)) (by decide)

theorem complemented : ¬ Pair.Complemented Nat.lcm Nat.gcd := fun ⟨z, e, h, k, g⟩ => by
  obtain rfl : z = 1 := (Nat.lcm_one_right z).symm.trans (h 1).2
  obtain rfl : e = 0 := (Nat.gcd_zero_right e).symm.trans (k 0).2
  obtain ⟨b, h1, h2⟩ := g 2
  have h1 : Nat.lcm 2 b = 0 := h1
  have b0 : b = 0 := by
    have : Nat.gcd 2 b * Nat.lcm 2 b = 2 * b := Nat.gcd_mul_lcm 2 b
    rw [h1] at this; omega
  subst b0; exact absurd h2 (by decide)

theorem non_zero_inversible : ¬ Pair.NonZeroInversible Nat.lcm Nat.gcd :=
  fun ⟨z, e, _, h, k, g⟩ => by
  obtain rfl : z = 1 := (Nat.lcm_one_right z).symm.trans (h 1).1
  obtain rfl : e = 0 := (Nat.gcd_zero_right e).symm.trans (k 0).1
  obtain ⟨b, h1, _⟩ := g 2 (by decide)
  exact absurd (Nat.eq_zero_of_gcd_eq_zero_left h1) (by decide)

-- Not proved here, though the rules may settle it: left-distributive, right-distributive, non-zero-inversible

end pair.nat.lcm_gcd
