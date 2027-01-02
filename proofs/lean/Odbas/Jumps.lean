import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Instances.Int
import Odbas.Steepness
import Odbas.Collatz

/-! Functions on ℕ and ℤ: whether the results of two numbers that follow each other can be far from each other. -/

namespace Odbas.Jumps
open Steepness

theorem far {a b c : ℕ} (h : b + c ≤ a) : (c : ℝ) ≤ dist a b := by
  rw [Nat.dist_eq]; have : (b : ℝ) + c ≤ a := by exact_mod_cast h
  exact (by linarith : (c : ℝ) ≤ a - b).trans (le_abs_self _)
theorem next (a : ℕ) : dist (a + 1) a = 1 := by rw [Nat.dist_eq]; push_cast; simp
/-- Pairs of neighbors with results that are further and further from each other. -/
theorem neighbors {f : ℕ → ℕ} (u : ℕ → ℕ) (h : ∀ n, f (u n) + n + 1 ≤ f (u n + 1) ∨ f (u n + 1) + n + 1 ≤ f (u n)) : ¬ Unary.Lipschitz f :=
  faster (fun n => u n + 1) u fun n => by
    rw [next, mul_one]
    have l : (n : ℝ) < (n + 1 : ℕ) := by push_cast; linarith
    rcases h n with k | k
    · exact l.trans_le (far (by omega))
    · rw [dist_comm]; exact l.trans_le (far (by omega))

theorem exp2 : ¬ Unary.Lipschitz fun a : ℕ => 2 ^ a := neighbors id fun n => .inl (by
  have := Nat.lt_two_pow_self (n := n); show 2 ^ n + n + 1 ≤ 2 ^ (n + 1); rw [pow_succ]; omega)
theorem factorial : ¬ Unary.Lipschitz Nat.factorial := neighbors (fun n => n + 2) fun n => .inl (by
  have := Nat.self_le_factorial (n + 2); rw [Nat.factorial_succ (n + 2)]; nlinarith)
theorem fibonacci : ¬ Unary.Lipschitz Nat.fib := neighbors (fun n => n + 6) fun n => .inl (by
  have := Nat.le_fib_self (show 5 ≤ n + 5 by omega)
  have e : Nat.fib (n + 6 + 1) = Nat.fib (n + 5) + Nat.fib (n + 6) := Nat.fib_add_two
  omega)
theorem collatz : ¬ Unary.Lipschitz collatz := neighbors (fun n => 2 * n) fun n => .inl (by
  rw [collatz_even]; have : Odbas.collatz (2 * n + 1) = 3 * (2 * n + 1) + 1 := by unfold Odbas.collatz; rw [if_neg (by omega)]
  omega)
theorem totient_half (k : ℕ) : Nat.totient (2 * k) ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.even_or_odd k with e | o
    · rw [Nat.totient_two_mul_of_even e]
      obtain ⟨j, rfl⟩ := e
      rcases Nat.eq_zero_or_pos j with rfl | p
      · simp
      · have := ih j (by omega); rw [← two_mul]; omega
    · rw [Nat.totient_two_mul_of_odd o]; exact Nat.totient_le k
theorem totient : ¬ Unary.Lipschitz Nat.totient :=
  neighbors (fun n => (Nat.exists_infinite_primes (2 * n + 10)).choose) fun n => .inr (by
    obtain ⟨l, p⟩ := (Nat.exists_infinite_primes (2 * n + 10)).choose_spec
    generalize (Nat.exists_infinite_primes (2 * n + 10)).choose = p' at *
    obtain ⟨k, e⟩ := p.odd_of_ne_two (by omega)
    have := totient_half (k + 1)
    rw [Nat.totient_prime p, show p' + 1 = 2 * (k + 1) by omega]; omega)
theorem divisor_count : ¬ PartialUnary.Lipschitz fun a b : ℕ => a ≠ 0 ∧ a.divisors.card = b := by
  have near (n : ℕ) := Nat.exists_prime_gt_modEq_one (k := 2 ^ (n + 3)) 1 (by positivity)
  refine faster_part (fun n => (near n).choose - 1) (fun n => (near n).choose) _ _ (fun n => ⟨?_, rfl⟩) (fun n => ⟨?_, rfl⟩) fun n => ?_
  · have := (near n).choose_spec.2.1; omega
  · have := (near n).choose_spec.2.1; omega
  · obtain ⟨p, l, m⟩ := (near n).choose_spec
    generalize (near n).choose = q at *
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    have d : 2 ^ (n + 3) ∣ r := by have := (Nat.modEq_iff_dvd' (by omega)).mp m.symm; simpa using this
    have c : n + 4 ≤ r.divisors.card := by
      have := Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega : r ≠ 0) d)
      rwa [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range] at this
    have e : (r + 1).divisors.card = 2 := by rw [p.divisors, Finset.card_pair (by omega)]
    rw [Nat.add_sub_cancel, dist_comm, next, mul_one, e]
    exact (by push_cast; linarith : (n : ℝ) < (n + 2 : ℕ)).trans_le (far (by omega))
theorem nth_prime : ¬ PartialUnary.Lipschitz fun a b : ℕ => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b := by
  have inf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOf_prime
  let c (n : ℕ) := Nat.count Nat.Prime ((n + 2).factorial + 2)
  have c0 (n : ℕ) : 1 ≤ c n := Nat.one_le_iff_ne_zero.mpr fun h => by
    have a := Nat.le_nth_count inf ((n + 2).factorial + 2)
    have b := Nat.nth_prime_zero_eq_two
    have f := Nat.factorial_pos (n + 2)
    change _ ≤ Nat.nth _ (c n) at a
    rw [h, b] at a; omega
  refine faster_part (fun n => c n + 1) c _ _ (fun n => ⟨by omega, rfl⟩) (fun n => ⟨by have := c0 n; omega, rfl⟩) fun n => ?_
  rw [next, mul_one, Nat.add_sub_cancel]
  have a : (n + 2).factorial + 2 ≤ Nat.nth Nat.Prime (c n) := Nat.le_nth_count inf _
  have b : Nat.nth Nat.Prime (c n - 1) < (n + 2).factorial + 2 := Nat.nth_lt_of_lt_count (by have := c0 n; show c n - 1 < c n; omega)
  have p : Nat.Prime (Nat.nth Nat.Prime (c n)) := Nat.prime_nth_prime _
  have l : (n + 2).factorial + n + 3 ≤ Nat.nth Nat.Prime (c n) := by
    by_contra h
    obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le a
    have i1 : i + 2 ≤ n + 2 := by omega
    have d : i + 2 ∣ Nat.nth Nat.Prime (c n) := by
      rw [e, add_assoc, add_comm 2 i]; exact (Nat.dvd_factorial (by omega) i1).add (dvd_refl _)
    rcases (Nat.dvd_prime p).mp d with k | k
    · omega
    · have := Nat.factorial_pos (n + 2); omega
  exact (by push_cast; linarith : (n : ℝ) < (n + 1 : ℕ)).trans_le (far (by omega))

/-! The inverses of the powers never move more than the number does. -/

theorem contracting {g : ℕ → ℕ → Prop} (s : ∀ a b x y, g a x → g b y → x ≤ y → a + y ≤ b + x) : PartialUnary.Lipschitz g :=
  lipschitz_of 1 zero_le_one fun a b x y ha hb => by
    have key : ∀ a b x y, g a x → g b y → x ≤ y → dist x y ≤ dist a b := fun a b x y ha hb l => by
      have h := s a b x y ha hb l
      have h' : (a : ℝ) + y ≤ b + x := by exact_mod_cast h
      have l' : (x : ℝ) ≤ y := by exact_mod_cast l
      rw [Nat.dist_eq, Nat.dist_eq, abs_sub_comm, abs_sub_comm (a : ℝ), abs_of_nonneg (by linarith)]
      exact (by linarith : (y : ℝ) - x ≤ b - a).trans (le_abs_self _)
    rw [one_mul]
    rcases le_total x y with l | l
    · exact key a b x y ha hb l
    · rw [dist_comm, dist_comm a]; exact key b a y x hb ha l
theorem contracting_int {g : ℤ → ℤ → Prop} (s : ∀ a b x y, g a x → g b y → x ≤ y → a + y ≤ b + x) : PartialUnary.Lipschitz g :=
  lipschitz_of 1 zero_le_one fun a b x y ha hb => by
    have key : ∀ a b x y, g a x → g b y → x ≤ y → dist x y ≤ dist a b := fun a b x y ha hb l => by
      have h := s a b x y ha hb l
      have h' : (a : ℝ) + y ≤ b + x := by exact_mod_cast h
      have l' : (x : ℝ) ≤ y := by exact_mod_cast l
      rw [Int.dist_eq, Int.dist_eq, abs_sub_comm, abs_sub_comm (a : ℝ), abs_of_nonneg (by linarith)]
      exact (by linarith : (y : ℝ) - x ≤ b - a).trans (le_abs_self _)
    rw [one_mul]
    rcases le_total x y with l | l
    · exact key a b x y ha hb l
    · rw [dist_comm, dist_comm a]; exact key b a y x hb ha l
theorem power_step {k : ℕ} (k0 : k ≠ 0) {x y : ℕ} (l : x ≤ y) : x ^ k + y ≤ y ^ k + x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  have := pow_add_pow_le (Nat.zero_le x) (Nat.zero_le d) k0
  have := Nat.le_self_pow k0 d
  omega
theorem exp_step {b : ℕ} (h : 2 ≤ b) {x y : ℕ} (l : x ≤ y) : b ^ x + y ≤ b ^ y + x := by
  induction y, l using Nat.le_induction with
  | base => exact le_rfl
  | succ y l ih =>
    have : 0 < b ^ y := by positivity
    have : 2 * b ^ y ≤ b ^ (y + 1) := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ h
    omega

end Odbas.Jumps
