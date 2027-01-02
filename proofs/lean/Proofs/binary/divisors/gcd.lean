import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Divisors
import Odbas.Symmetries

/-! (Div(n), gcd) -/

namespace binary.divisors.gcd
open Odbas

private theorem ne : (⊥ : Divisors 2) ≠ ⊤ := Divisors.bot_ne_top (by decide)
private abbrev two : Divisors 6 := ⟨2, by decide⟩
private abbrev three : Divisors 6 := ⟨3, by decide⟩

theorem closed :
    ∀ (n : ℕ) [NeZero n], Binary.Closed (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun _ _ => Bounded.closed Bounded.meet

theorem well_defined :
    ∀ (n : ℕ) [NeZero n], Binary.WellDefined (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun _ _ => Bounded.wellDefined Bounded.meet

theorem associative :
    ∀ (n : ℕ) [NeZero n], Binary.Associative (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun _ _ => Bounded.associative Bounded.meet

theorem commutative :
    ∀ (n : ℕ) [NeZero n], Binary.Commutative (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun _ _ => Bounded.commutative Bounded.meet

theorem idempotent :
    ∀ (n : ℕ) [NeZero n], Binary.Idempotent (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun _ _ => Bounded.idempotent Bounded.meet

theorem unital :
    ∀ (n : ℕ) [NeZero n], Binary.Unital (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun _ _ => Bounded.unital Bounded.meet

theorem absorbant :
    ∀ (n : ℕ) [NeZero n], Binary.Absorbant (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun _ _ => Bounded.absorbant Bounded.meet

theorem medial :
    ∀ (n : ℕ) [NeZero n], Binary.Medial (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun _ _ => Bounded.medial Bounded.meet

theorem left_autodistributive :
    ∀ (n : ℕ) [NeZero n], Binary.LeftAutodistributive (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun _ _ => Bounded.leftAutodistributive Bounded.meet

theorem uniquely_regular :
    ∀ (n : ℕ) [NeZero n], Binary.UniquelyRegular (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun _ _ => Bounded.uniquelyRegular Bounded.meet

theorem weakly_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.WeaklyInversible (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_weaklyInversible Bounded.meet ne (h 2)

theorem left_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftInversible (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_leftInversible Bounded.meet ne (h 2)

theorem right_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightInversible (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_rightInversible Bounded.meet ne (h 2)

theorem left_cancellative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftCancellative (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_leftCancellative Bounded.meet ne (h 2)

theorem right_cancellative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightCancellative (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_rightCancellative Bounded.meet ne (h 2)

theorem centerless :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Centerless (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_centerless Bounded.meet ne (h 2)

theorem anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Anticommutative (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_anticommutative Bounded.meet ne (h 2)

theorem left_anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAnticommutative (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_leftAnticommutative Bounded.meet ne (h 2)

theorem right_anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAnticommutative (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_rightAnticommutative Bounded.meet ne (h 2)

theorem unipotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Unipotent (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_unipotent Bounded.meet ne (h 2)

theorem periodic :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Periodic (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_periodic Bounded.meet ne (h 2)

theorem left_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZeropotent (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_leftZeropotent Bounded.meet ne (h 2)

theorem right_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightZeropotent (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_rightZeropotent Bounded.meet ne (h 2)

theorem left_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftUnar (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_leftUnar Bounded.meet ne (h 2)

theorem right_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightUnar (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_rightUnar Bounded.meet ne (h 2)

theorem left_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZero (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_leftZero Bounded.meet ne (h 2)

theorem right_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightZero (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_rightZero Bounded.meet ne (h 2)

theorem central :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Central (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_central Bounded.meet ne (h 2)

theorem left_divisible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftDivisible (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_leftDivisible Bounded.meet ne (h 2)

theorem right_divisible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightDivisible (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Bounded.not_rightDivisible Bounded.meet ne (h 2)

theorem conservative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Conservative (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => by
  rcases h 6 two three with k | k <;> exact absurd (congrArg Subtype.val k) (by decide)

private def turned (x : Divisors 6) : Divisors 6 := if x.1 = 2 then ⟨3, by decide⟩ else if x.1 = 3 then ⟨2, by decide⟩ else x
private theorem four (x : Divisors 6) : x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨ x = ⟨3, by decide⟩ ∨ x = ⟨6, by decide⟩ := by
  have h := Nat.le_of_dvd (by decide) x.2
  have d := x.2
  have : x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 6 := by
    generalize x.1 = y at h d; interval_cases y <;> revert d <;> decide
  rcases this with e | e | e | e
  · exact .inl (Divisors.ext e)
  · exact .inr (.inl (Divisors.ext e))
  · exact .inr (.inr (.inl (Divisors.ext e)))
  · exact .inr (.inr (.inr (Divisors.ext e)))
private theorem turned_back (x : Divisors 6) : turned (turned x) = x := by rcases four x with rfl | rfl | rfl | rfl <;> rfl
private theorem turned_both (x y : Divisors 6) : turned (Divisors.gcd x y) = Divisors.gcd (turned x) (turned y) := by
  rcases four x with rfl | rfl | rfl | rfl <;> rcases four y with rfl | rfl | rfl | rfl <;> exact Divisors.ext (by decide)

theorem rigid :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Rigid (Odbas.Divisors.gcd : Odbas.Divisors n → Odbas.Divisors n → Odbas.Divisors n) :=
  fun h => Symmetries.not_rigid turned turned_back turned_both (a := (⟨2, by decide⟩ : Divisors 6)) (fun h => absurd (congrArg Subtype.val h) (by decide)) (h 6)

end binary.divisors.gcd
