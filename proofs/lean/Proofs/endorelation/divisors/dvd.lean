import Mathlib.Tactic.IntervalCases
import Odbas.Between
import Odbas.Complete
import Odbas.Divisors
import Odbas.RelationMoves
import Odbas.Sizes

/-! (Div(n), ∣) -/

namespace endorelation.divisors.dvd
open Odbas

private theorem ne : (⊥ : Divisors 2) ≠ ⊤ := Divisors.bot_ne_top (by decide)
private abbrev two : Divisors 6 := ⟨2, by decide⟩
private abbrev three : Divisors 6 := ⟨3, by decide⟩
private abbrev two' : Divisors 12 := ⟨2, by decide⟩
private abbrev three' : Divisors 12 := ⟨3, by decide⟩
private abbrev four : Divisors 12 := ⟨4, by decide⟩

theorem reflexive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Reflexive (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun _ _ => Bounded.Order.reflexive

theorem anti_symmetric :
    ∀ (n : ℕ) [NeZero n], Endorelation.AntiSymmetric (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun _ _ => Bounded.Order.antiSymmetric

theorem transitive :
    ∀ (n : ℕ) [NeZero n], Endorelation.Transitive (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun _ _ => Bounded.Order.transitive

theorem has_least :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasLeast (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun _ _ => Bounded.Order.hasLeast

theorem has_greatest :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasGreatest (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun _ _ => Bounded.Order.hasGreatest

theorem has_increasing_pair :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasIncreasingPair (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun _ _ => Bounded.Order.hasIncreasingPair

/-- 1 is the only divisor of 1. -/
private theorem single (a b : Divisors 1) : a = b :=
  Subtype.ext ((Nat.dvd_one.mp a.2).trans (Nat.dvd_one.mp b.2).symm)

theorem many_to_many :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.ManyToMany (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => (h 1).1 fun a _ c _ _ => single a c

theorem set_like :
    ∀ (n : ℕ) [NeZero n], Endorelation.SetLike (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun _ _ => Endorelation.setLike _

theorem symmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Symmetric (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Bounded.Order.not_symmetric ne (h 2)

theorem left_unique :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.LeftUnique (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Bounded.Order.not_leftUnique ne (h 2)

theorem right_unique :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.RightUnique (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Bounded.Order.not_rightUnique ne (h 2)

theorem difunctional :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Difunctional (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Bounded.Order.not_difunctional ne (h 2)

theorem compatible :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Compatible (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Bounded.Order.not_compatible ne (h 2)

theorem comparable :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Comparable (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Bounded.Order.not_comparable (a := two) (b := three) (by decide) (by decide) (h 6)

theorem cotransitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Cotransitive (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Bounded.Order.not_cotransitive (a := two) (b := three) (by decide) (by decide) (h 6)

theorem ferrers :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Ferrers (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Bounded.Order.not_ferrers (a := two) (b := three) (by decide) (by decide) (h 6)

theorem semitransitive :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Semitransitive (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Bounded.Order.not_semitransitive (a := two) (b := three) (by decide) (by decide) (h 6)

theorem transitivity_of_incomparability :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.TransitivityOfIncomparability (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => Bounded.Order.not_transitivityOfIncomparability
    (a := two') (b := three') (c := four) (by decide) (by decide) (by decide)
    (by decide) (by decide) (h 12)

theorem locally_finite :
    ∀ (n : ℕ) [NeZero n], Endorelation.LocallyFinite (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Between.finite

theorem dedekind_complete :
    ∀ (n : ℕ) [NeZero n], Endorelation.DedekindComplete (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ => Complete.of_sup Divisors.lcm (fun a => Nat.dvd_refl a.1) (fun _ _ _ => Nat.dvd_trans)
    (fun a b => Nat.dvd_lcm_left a.1 b.1) (fun a b => Nat.dvd_lcm_right a.1 b.1) fun _ _ _ => Nat.lcm_dvd

theorem has_joins :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasJoins (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ a b => ⟨Divisors.lcm a b, Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _, fun _ => Nat.lcm_dvd⟩

theorem has_meets :
    ∀ (n : ℕ) [NeZero n], Endorelation.HasMeets (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun n _ a b => ⟨Divisors.gcd a b, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _, fun _ => Nat.dvd_gcd⟩

theorem rigid :
    ¬ ∀ (n : ℕ) [NeZero n], Endorelation.Rigid (Odbas.Divisors.Dvd : Odbas.Divisors n → Odbas.Divisors n → Prop) :=
  fun h => (RelationMoves.twice (R := (Divisors.Dvd : Divisors 6 → Divisors 6 → Prop))
    (fun a => ⟨Symmetries.swap a.1, by
      have h : Symmetries.swap a.1 ∣ Symmetries.swap (2 * 3) := Symmetries.swap_dvd.mpr a.2
      rwa [Symmetries.swap_mul, Symmetries.swap_two, Symmetries.swap_prime Nat.prime_three, if_neg (by decide), if_pos rfl] at h⟩) (fun a => Subtype.ext (Symmetries.swap_swap a.1))
    (fun _ _ => Symmetries.swap_dvd.mpr) ⟨2, by decide⟩ fun e => by
      have e := congrArg Subtype.val e
      exact absurd (Symmetries.swap_two.symm.trans e) (by decide)).not_rigid (h 6)

end endorelation.divisors.dvd
