import Odbas

/-! (ℕ, lcm, gcd) -/

namespace pair.nat.lcm_gcd
open Odbas Odbas.Pair


theorem absorptive : Absorptive Nat.lcm Nat.gcd :=
  fun a b => ⟨Nat.lcm_eq_left (Nat.gcd_dvd_left a b), Nat.gcd_eq_left (Nat.dvd_lcm_left a b)⟩

theorem annihilating : Annihilating Nat.lcm Nat.gcd :=
  ⟨1, fun a => ⟨⟨Nat.lcm_one_left a, Nat.lcm_one_right a⟩, Nat.gcd_one_left a, Nat.gcd_one_right a⟩⟩

-- Not proved here, though the rules may settle it: left-distributive, right-distributive, non-zero-inversible

end pair.nat.lcm_gcd
