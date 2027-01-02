import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.NumberTheory.PrimeCounting
import Odbas
import Odbas.Between
import Odbas.Complete
import Odbas.RelationMoves

/-! (ℕ, ∣) -/

namespace endorelation.nat.dvd
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem empty : ¬ Empty ((· ∣ ·) : Nat → Nat → Prop) := fun h => absurd (h 0 0) (by decide)
theorem identity : ¬ Identity ((· ∣ ·) : Nat → Nat → Prop) := fun h => absurd (h 1 0) (by decide)
theorem anti_identity : ¬ AntiIdentity ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem anti_reflexive : ¬ AntiReflexive ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0) (by decide)
theorem coreflexive : ¬ Coreflexive ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 1 0) (by decide)
theorem anti_coreflexive : ¬ AntiCoreflexive ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem symmetric : ¬ Endorelation.Symmetric ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 1 0) (by decide)
theorem asymmetric : ¬ Endorelation.Asymmetric ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem anti_asymmetric : ¬ AntiAsymmetric ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem anti_transitive : ¬ AntiTransitive ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0 0) (by decide)
theorem left_unique : ¬ LeftUnique ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0 1) (by decide)
theorem right_unique : ¬ RightUnique ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 1 0 1) (by decide)
theorem left_euclidean : ¬ LeftEuclidean ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0 1) (by decide)
theorem right_euclidean : ¬ RightEuclidean ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 1 0 1) (by decide)
theorem incomparable : ¬ Incomparable ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem trichotomous : ¬ Trichotomous ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)

theorem reflexive : Endorelation.Reflexive ((· ∣ ·) : Nat → Nat → Prop) := Nat.dvd_refl

theorem transitive : Endorelation.Transitive ((· ∣ ·) : Nat → Nat → Prop) := fun _ _ _ => Nat.dvd_trans

theorem anti_symmetric : AntiSymmetric ((· ∣ ·) : Nat → Nat → Prop) := fun _ _ => Nat.dvd_antisymm

theorem cotransitive : ¬ Cotransitive ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 2 3 2) (by decide)

theorem transitivity_of_incomparability : ¬ TransitivityOfIncomparability ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 2 3 4) (by decide)

theorem complete : ¬ Complete ((· ∣ ·) : Nat → Nat → Prop) := fun h => absurd (h 2 3) (by decide)

theorem has_least : HasLeast ((· ∣ ·) : Nat → Nat → Prop) := ⟨1, Nat.one_dvd⟩

theorem has_greatest : HasGreatest ((· ∣ ·) : Nat → Nat → Prop) := ⟨0, Nat.dvd_zero⟩

theorem downward_directed : DownwardDirected ((· ∣ ·) : Nat → Nat → Prop) :=
  fun a b => ⟨1, Nat.one_dvd a, Nat.one_dvd b⟩
theorem ferrers : ¬ Ferrers ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 2 2 3 3 (by decide) (by decide)) (by decide)
theorem semitransitive : ¬ Semitransitive ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 2 2 2 3 (by decide) (by decide)) (by decide)
theorem difunctional : ¬ Difunctional ((· ∣ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0 1 1) (by decide)

theorem has_increasing_pair : ¬ HasIncreasingPair ((· ∣ ·) : Nat → Nat → Prop) := fun h => by
  -- no prime number divides another one
  obtain ⟨i, j, l, k⟩ := h (Nat.nth Nat.Prime)
  have prime (i : Nat) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime l).ne ((Nat.prime_dvd_prime_iff_eq (prime i) (prime j)).mp k)

theorem set_like : Endorelation.SetLike ((· ∣ ·) : Nat → Nat → Prop) := Endorelation.setLike _

-- Not proved here, though the rules may settle it: left-quasi-reflexive, right-quasi-reflexive, quasi-transitive, well-founded, left-total, right-total, dense, comparable, has-increasing-pair, subsets-have-least

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ∣ ·) : Nat → Nat → Prop) :=
  Between.infinite 1 0 id (fun _ _ h => h) fun n => ⟨one_dvd n, dvd_zero n⟩

theorem dedekind_complete : Endorelation.DedekindComplete ((· ∣ ·) : Nat → Nat → Prop) :=
  fun Z ⟨x, hx⟩ ⟨u, hu⟩ => by
    obtain ⟨m, a, b⟩ := Complete.dvd (A := ℤ) (fun z => Z z.natAbs) ⟨x, hx⟩ ⟨u, fun z hz => Int.natAbs_dvd_natAbs.mp (hu _ hz)⟩
    exact ⟨m.natAbs, fun z hz => Int.natCast_dvd.mp (a z hz), fun v hv => Int.natAbs_dvd_natAbs.mpr
      (b v fun z hz => Int.natAbs_dvd_natAbs.mp (hv _ hz))⟩

theorem rigid : ¬ Endorelation.Rigid ((· ∣ ·) : Nat → Nat → Prop) :=
  RelationMoves.nat_dvd.not_rigid

theorem has_joins : Endorelation.HasJoins ((· ∣ ·) : Nat → Nat → Prop) :=
  fun a b => ⟨Nat.lcm a b, Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _, fun _ => Nat.lcm_dvd⟩

theorem has_meets : Endorelation.HasMeets ((· ∣ ·) : Nat → Nat → Prop) :=
  fun a b => ⟨Nat.gcd a b, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _, fun _ => Nat.dvd_gcd⟩

end endorelation.nat.dvd
