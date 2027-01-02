import Mathlib.Algebra.Order.Ring.Int
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Tetration
import Proofs.binary.nat.tetration

/-! (ℤ, ↑↑) -/

namespace binary.int.tetration
open Odbas

private theorem p : Tetration.Powers (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : ℤ → ℤ → ℤ → Prop) where
  same m n c := by
    simp only [Int.natAbs_natCast, Int.natCast_nonneg, true_or, true_and]
    push_cast; exact eq_comm
  func h k := h.2.symm.trans k.2
  one a := ⟨.inl (by decide), pow_one a⟩
  one_left h := h.2.symm.trans (one_pow _)
  zero h := h.2.symm.trans (pow_zero _)
private abbrev Tower := Tetration.Tower (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c : ℤ → ℤ → ℤ → Prop)
/-- For a negative number, a tower is that number: only −1 has some of more than one step. -/
private theorem negative {a : ℤ} (h : a < 0) : ∀ {n : ℕ} {x : ℤ}, Tower a (n + 1) x → x = a
  | 0, _, ⟨_, rfl, _, e⟩ => by rw [← e]; exact pow_one a
  | n + 1, x, ⟨w, k, d, e⟩ => by
    obtain rfl := negative h k
    obtain rfl : w = -1 := by omega
    rw [← e]; rfl
private theorem injective {a b x : ℤ} {n : ℕ} (n0 : n ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (h : Tower a n x)
    (k : Tower b n x) : a = b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0
  rcases lt_or_gt_of_ne ha with l | l <;> rcases lt_or_gt_of_ne hb with m | m
  · exact (negative l h).symm.trans (negative m k)
  · obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le m.le
    have := (p.towers _ _ _).mp k; have := negative l h; omega
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le l.le
    have := (p.towers _ _ _).mp h; have := negative m k; omega
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le l.le
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le m.le
    have h := (p.towers _ _ _).mp h; have k := (p.towers _ _ _).mp k
    have := Tetration.injective n0 (by omega) (by omega) (by exact_mod_cast h.symm.trans k : Tetration.tower a (n + 1) = Tetration.tower b (n + 1))
    rw [this]

theorem left_cancellative :
    ¬ Partial.LeftCancellative (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.leftCancellative_among p.part binary.nat.tetration.left_cancellative

theorem right_cancellative :
    ¬ Partial.RightCancellative (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.rightCancellative_among p.part binary.nat.tetration.right_cancellative

theorem right_cancellative_except :
    Partial.Except.RightCancellative (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) 0 :=
  by
  rintro _ b c x n0 hb hc ⟨n, rfl, h⟩ ⟨m, e, k⟩
  obtain rfl : n = m := by exact_mod_cast e
  exact injective (by exact_mod_cast n0) hb hc h k

theorem associative :
    ¬ Partial.Associative (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.associative_among p.part binary.nat.tetration.associative

theorem flexible :
    ¬ Partial.Flexible (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.flexible_among p.part binary.nat.tetration.flexible

theorem commutative :
    ¬ Partial.Commutative (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.commutative_among p.part binary.nat.tetration.commutative

theorem idempotent :
    ¬ Partial.Idempotent (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.idempotent_among p.part binary.nat.tetration.idempotent

theorem conservative :
    ¬ Partial.Conservative (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.conservative_among p.part binary.nat.tetration.conservative

theorem unipotent :
    ¬ Partial.Unipotent (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.unipotent_among p.part binary.nat.tetration.unipotent

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.leftZeropotent_among p.part binary.nat.tetration.left_zeropotent

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.rightZeropotent_among p.part binary.nat.tetration.right_zeropotent

theorem left_unar :
    ¬ Partial.LeftUnar (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.leftUnar_among p.part binary.nat.tetration.left_unar

theorem right_unar :
    ¬ Partial.RightUnar (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.rightUnar_among p.part binary.nat.tetration.right_unar

theorem left_zero :
    ¬ Partial.LeftZero (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.leftZero_among p.part binary.nat.tetration.left_zero

theorem right_zero :
    ¬ Partial.RightZero (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.rightZero_among p.part binary.nat.tetration.right_zero

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.leftAutodistributive_among p.part binary.nat.tetration.left_autodistributive

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.rightAutodistributive_among p.part binary.nat.tetration.right_autodistributive

theorem left_alternative :
    ¬ Partial.LeftAlternative (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.leftAlternative_among p.part binary.nat.tetration.left_alternative

theorem right_alternative :
    ¬ Partial.RightAlternative (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.rightAlternative_among p.part binary.nat.tetration.right_alternative

theorem moufang :
    ¬ Partial.Moufang (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.moufang_among p.part binary.nat.tetration.moufang

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.leftSemimedial_among p.part binary.nat.tetration.left_semimedial

theorem right_semimedial :
    ¬ Partial.RightSemimedial (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.rightSemimedial_among p.part binary.nat.tetration.right_semimedial

theorem medial :
    ¬ Partial.Medial (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.medial_among p.part binary.nat.tetration.medial

theorem jordan_identity :
    ¬ Partial.JordanIdentity (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.jordanIdentity_among p.part binary.nat.tetration.jordan_identity

theorem central :
    ¬ Partial.Central (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.central_among p.part binary.nat.tetration.central

theorem power_associative :
    ¬ Partial.PowerAssociative (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Part.powerAssociative_among p.part binary.nat.tetration.power_associative

theorem unital :
    ¬ Partial.Unital (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Partial.unital_of_no_neutral Tetration.Powers.no_neutral

theorem centerless :
    ¬ Partial.Centerless (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Partial.centerless_of_no_neutral Tetration.Powers.no_neutral

theorem inversible :
    ¬ Partial.Inversible (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Partial.inversible_of_no_neutral Tetration.Powers.no_neutral

theorem left_inversible :
    ¬ Partial.LeftInversible (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Partial.leftInversible_of_no_neutral Tetration.Powers.no_neutral

theorem right_inversible :
    ¬ Partial.RightInversible (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Partial.rightInversible_of_no_neutral Tetration.Powers.no_neutral

theorem anticommutative :
    ¬ Partial.Anticommutative (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Partial.anticommutative_of_no_neutral Tetration.Powers.no_neutral

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Partial.leftAnticommutative_of_no_neutral Tetration.Powers.no_neutral

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Partial.rightAnticommutative_of_no_neutral Tetration.Powers.no_neutral

theorem periodic :
    ¬ Partial.Periodic (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Partial.periodic_of_no_neutral Tetration.Powers.no_neutral

theorem closed :
    ¬ Partial.Closed (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Partial.not_closed Tetration.Powers.no

theorem left_unital :
    ¬ Partial.LeftUnital (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Tetration.Powers.not_leftUnital

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  p.not_weaklyInversible

theorem regular :
    ¬ Partial.Regular (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Tetration.Powers.not_regular

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Tetration.Powers.not_uniquelyRegular

theorem absorbant :
    ¬ Partial.Absorbant (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  p.not_absorbant

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  p.not_rightAbsorbant

theorem left_divisible :
    ¬ Partial.LeftDivisible (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Tetration.Powers.not_leftDivisible

theorem right_divisible :
    ¬ Partial.RightDivisible (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  p.not_rightDivisible

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Tetration.Powers.not_leftAbsorbant

theorem left_absorbant_where_defined :
    Partial.WhereDefined.LeftAbsorbant (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  p.leftAbsorbant

theorem well_defined :
    Partial.WellDefined (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  p.wellDefined

theorem right_unital :
    Partial.RightUnital (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  p.rightUnital

theorem left_involutory :
    ¬ Partial.LeftInvolutory (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    ¬ Partial.TorsionFree (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Repeats.not_complete_of (z := 1) (b := 0) (fun _ h => p.from_one h) zero_ne_one

theorem semisymmetric :
    ¬ Partial.Semisymmetric (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent :
    ¬ Partial.Nilpotent (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable :
    ¬ Partial.Solvable (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Partial.not_solvable_of closed

theorem simple :
    ¬ Partial.Simple (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  LeftRegular.not_of_unital well_defined right_unital idempotent

theorem radicable :
    ¬ Partial.Radicable (Odbas.Tetration.Tetration (fun a b c => (0 ≤ b ∨ a = 1 ∨ a = -1) ∧ a ^ b.natAbs = c) : ℤ → ℤ → ℤ → Prop) :=
  Radicable.Parts.not_tetration p

end binary.int.tetration
