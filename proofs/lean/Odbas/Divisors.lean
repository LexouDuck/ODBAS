import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Factorization.Basic
import Odbas.BoundedLattices

/-! The divisors of a number n. They are a lattice: the greatest common divisor is the meet, and the
least common multiple the join. -/

namespace Odbas

/-- The numbers that divide n. -/
def Divisors (n : ℕ) : Type := {d : ℕ // d ∣ n}

namespace Divisors
variable {n : ℕ}

def gcd (a b : Divisors n) : Divisors n := ⟨Nat.gcd a.1 b.1, (Nat.gcd_dvd_left _ _).trans a.2⟩
def lcm (a b : Divisors n) : Divisors n := ⟨Nat.lcm a.1 b.1, Nat.lcm_dvd a.2 b.2⟩
def Dvd (a b : Divisors n) : Prop := a.1 ∣ b.1

theorem ext {a b : Divisors n} (h : a.1 = b.1) : a = b := Subtype.ext h

/-- For each prime, gcd and lcm are the minimum and the maximum of its exponents. -/
private theorem distrib (a b c : ℕ) : Nat.gcd (Nat.lcm a b) (Nat.lcm a c) = Nat.lcm a (Nat.gcd b c) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  have ab := Nat.lcm_ne_zero ha.ne' hb.ne'
  have ac := Nat.lcm_ne_zero ha.ne' hc.ne'
  have bc := Nat.gcd_ne_zero_left (n := c) hb.ne'
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left ab) (Nat.lcm_ne_zero ha.ne' bc)
  intro p
  rw [Nat.factorization_gcd ab ac, Nat.factorization_lcm ha.ne' hb.ne', Nat.factorization_lcm ha.ne' hc.ne',
    Nat.factorization_lcm ha.ne' bc, Nat.factorization_gcd hb.ne' hc.ne']
  simp [max_min_distrib_left]

instance : DistribLattice (Divisors n) where
  le := Dvd
  le_refl a := Nat.dvd_refl a.1
  le_trans _ _ _ := Nat.dvd_trans
  le_antisymm _ _ h k := ext (Nat.dvd_antisymm h k)
  sup := lcm
  le_sup_left _ _ := Nat.dvd_lcm_left _ _
  le_sup_right _ _ := Nat.dvd_lcm_right _ _
  sup_le _ _ _ := Nat.lcm_dvd
  inf := gcd
  inf_le_left _ _ := Nat.gcd_dvd_left _ _
  inf_le_right _ _ := Nat.gcd_dvd_right _ _
  le_inf _ _ _ := Nat.dvd_gcd
  le_sup_inf a b c := (distrib a.1 b.1 c.1).dvd
instance : BoundedOrder (Divisors n) where
  bot := ⟨1, Nat.one_dvd n⟩
  bot_le a := Nat.one_dvd a.1
  top := ⟨n, Nat.dvd_refl n⟩
  le_top a := a.2
instance [NeZero n] : Finite (Divisors n) :=
  Finite.of_injective (fun a => (⟨a.1, Nat.lt_succ_of_le (Nat.le_of_dvd (NeZero.pos n) a.2)⟩ : Fin (n + 1)))
    fun _ _ h => ext (congrArg Fin.val h)

instance (a b : Divisors n) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.1 ∣ b.1))

theorem bot_ne_top (h : n ≠ 1) : (⊥ : Divisors n) ≠ ⊤ := fun k => h (congrArg Subtype.val k).symm

end Odbas.Divisors
