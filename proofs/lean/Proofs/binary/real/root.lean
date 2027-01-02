import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Powers
import Odbas.Radicable
import Odbas.Repeats

/-! (ℝ, √) -/

namespace binary.real.root
open Odbas

private theorem injective {n : ℕ} (n0 : n ≠ 0) {x y : ℝ} (e : x ^ n = y ^ n) (hx : 0 ≤ x ∨ n % 2 = 1)
    (hy : 0 ≤ y ∨ n % 2 = 1) : x = y := by
  rcases Nat.even_or_odd n with p | p
  · have p : n % 2 = 0 := Nat.even_iff.mp p
    exact (pow_left_inj₀ (hx.resolve_right (by omega)) (hy.resolve_right (by omega)) n0).mp e
  · exact p.strictMono_pow.injective e
private theorem r : Powers.Roots (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) where
  whole := fun ⟨n, n0, e, h, _⟩ => ⟨n, n0, e, h⟩
  value m n n0 := ⟨n, n0, rfl, rfl, .inl m.cast_nonneg⟩
  same := fun ⟨n, n0, e, h, p⟩ ⟨m, _, e', h', p'⟩ => by
    obtain rfl : n = m := by exact_mod_cast e.symm.trans e'
    exact injective n0 (h.trans h'.symm) p p'
private theorem one (a : ℝ) : (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) a 1 a :=
  ⟨1, one_ne_zero, by simp, pow_one a, .inr rfl⟩

theorem closed :
    ¬ Partial.Closed (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_closed r

theorem well_defined :
    Partial.WellDefined (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.wellDefined r

theorem associative :
    ¬ Partial.Associative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_associative r

theorem flexible :
    ¬ Partial.Flexible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_flexible r

theorem commutative :
    ¬ Partial.Commutative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_commutative r

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_unipotent r

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_leftZeropotent r

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_rightZeropotent r

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_leftUnar r

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_rightUnar r

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_leftAutodistributive r

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_rightAutodistributive r

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_leftAlternative r

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_rightAlternative r

theorem moufang :
    ¬ Partial.Moufang (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_moufang r

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_leftSemimedial r

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_rightSemimedial r

theorem medial :
    ¬ Partial.Medial (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_medial r

theorem left_cancellative :
    ¬ Partial.LeftCancellative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_leftCancellative r

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_rightAbsorbant r

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_rightDivisible r

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.jordanIdentity r

theorem right_cancellative :
    Partial.RightCancellative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.rightCancellative r

theorem right_unital :
    Partial.RightUnital (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.rightUnital r one

theorem left_unital :
    ¬ Partial.LeftUnital (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.not_leftUnital (Powers.no r)

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.not_weaklyInversible (Powers.no r)

theorem regular :
    ¬ Partial.Regular (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.not_regular (Powers.no r)

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.not_uniquelyRegular (Powers.no r)

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.not_absorbant (Powers.no r)

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.not_leftAbsorbant (Powers.no r)

theorem left_absorbant_where_defined :
    Partial.WhereDefined.LeftAbsorbant (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.leftAbsorbant r

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.not_idempotent (Powers.no r)

theorem conservative :
    ¬ Partial.Conservative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.not_conservative (Powers.no r)

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.not_leftZero (Powers.no r)

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.not_rightZero (Powers.no r)

theorem central :
    ¬ Partial.Central (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.not_central (Powers.no r)

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.not_leftDivisible (Powers.no r)

theorem unital :
    ¬ Partial.Unital (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.unital_of_no_neutral (Partial.no_neutral (Powers.no r))

theorem centerless :
    ¬ Partial.Centerless (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.centerless_of_no_neutral (Partial.no_neutral (Powers.no r))

theorem inversible :
    ¬ Partial.Inversible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.inversible_of_no_neutral (Partial.no_neutral (Powers.no r))

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.leftInversible_of_no_neutral (Partial.no_neutral (Powers.no r))

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.rightInversible_of_no_neutral (Partial.no_neutral (Powers.no r))

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.anticommutative_of_no_neutral (Partial.no_neutral (Powers.no r))

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.leftAnticommutative_of_no_neutral (Partial.no_neutral (Powers.no r))

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.rightAnticommutative_of_no_neutral (Partial.no_neutral (Powers.no r))

theorem periodic :
    ¬ Partial.Periodic (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.periodic_of_no_neutral (Partial.no_neutral (Powers.no r))

theorem power_associative :
    ¬ Partial.PowerAssociative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Powers.not_powerAssociative r (x := √2) (v := √√2)
    ⟨2, two_ne_zero, rfl, by simp, .inl (Real.sqrt_nonneg _)⟩
    ⟨2, two_ne_zero, rfl, Real.sq_sqrt (Real.sqrt_nonneg _), .inl (Real.sqrt_nonneg _)⟩

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    ¬ Partial.TorsionFree (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Repeats.not_complete_of (z := 0) (b := 1) (fun v ⟨n, n0, e, _⟩ => absurd (by exact_mod_cast e.symm) n0) one_ne_zero

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent :
    ¬ Partial.Nilpotent (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable :
    ¬ Partial.Solvable (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.not_solvable_of closed

theorem simple :
    ¬ Partial.Simple (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  LeftRegular.not_of_unital well_defined right_unital idempotent

theorem radicable :
    ¬ Partial.Radicable (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℝ → ℝ → ℝ → Prop) :=
  Radicable.Parts.not_root (a := 2) fun x ⟨n, _, e, h, _⟩ => ⟨n, by rw [e] at h; exact_mod_cast h⟩

end binary.real.root
