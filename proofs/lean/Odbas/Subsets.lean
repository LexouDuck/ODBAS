import Mathlib.Data.Set.SymmDiff
import Odbas.Endorelation
import Odbas.Binary
import Odbas.Pair
import Odbas.Unary

/-! What the proofs about the subsets of a set `X` share. A property fails when it does for some `X`.
A set with two elements is nearly always enough: it has four subsets, and `subsets` tries them all. -/

namespace Odbas.Subsets

/-- The subset of {true, false} with `true` if `a`, and `false` if `b`. -/
def of (a b : Bool) : Set Bool := {x | (x && a || !x && b) = true}

theorem of_eq (s : Set Bool) : ∃ a b, s = of a b := by
  classical
  refine ⟨decide (true ∈ s), decide (false ∈ s), Set.ext fun x => ?_⟩
  cases x <;> simp [of]
theorem forall_set {p : Set Bool → Prop} : (∀ s, p s) ↔ ∀ a b, p (of a b) :=
  ⟨fun h a b => h _, fun h s => by obtain ⟨a, b, rfl⟩ := of_eq s; exact h a b⟩
theorem exists_set {p : Set Bool → Prop} : (∃ s, p s) ↔ ∃ a b, p (of a b) :=
  ⟨fun ⟨s, h⟩ => by obtain ⟨a, b, rfl⟩ := of_eq s; exact ⟨a, b, h⟩, fun ⟨a, b, h⟩ => ⟨_, h⟩⟩
variable {a b c d : Bool}
theorem of_inj : of a b = of c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have t := Set.ext_iff.mp h true
    have f := Set.ext_iff.mp h false
    simp [of] at t f; exact ⟨t, f⟩
  · rintro ⟨rfl, rfl⟩; rfl
theorem of_union : of a b ∪ of c d = of (a || c) (b || d) := by ext x; cases x <;> simp [of]
theorem of_inter : of a b ∩ of c d = of (a && c) (b && d) := by ext x; cases x <;> simp [of]
theorem of_diff : of a b \ of c d = of (a && !c) (b && !d) := by ext x; cases x <;> simp [of]
theorem of_compl : (of a b)ᶜ = of (!a) (!b) := by ext x; cases x <;> simp [of]
theorem of_symmDiff : symmDiff (of a b) (of c d) = of (a ^^ c) (b ^^ d) := by
  ext x; cases x <;> cases a <;> cases c <;> cases b <;> cases d <;> simp [of, Set.mem_symmDiff]
theorem of_subset : of a b ⊆ of c d ↔ (a = true → c = true) ∧ (b = true → d = true) := by
  constructor
  · intro h
    have t := @h true
    have f := @h false
    simp [of] at t f; exact ⟨t, f⟩
  · rintro ⟨h, g⟩ x; cases x <;> simp [of] <;> assumption
theorem of_ssubset : of a b ⊂ of c d ↔
    ((a = true → c = true) ∧ (b = true → d = true)) ∧ ¬ ((c = true → a = true) ∧ (d = true → b = true)) := by
  rw [ssubset_iff_subset_not_subset, of_subset, of_subset]

/-- Tries all the subsets of a set with two elements. -/
macro "subsets" : tactic => `(tactic| (
  simp only [
    Binary.Neutral, Binary.WellDefined, Binary.Closed, Binary.Unital, Binary.LeftUnital,
    Binary.RightUnital, Binary.Inversible, Binary.LeftInversible, Binary.RightInversible,
    Binary.WeaklyInversible, Binary.Regular, Binary.UniquelyRegular, Binary.LeftCancellative,
    Binary.RightCancellative, Binary.Associative, Binary.Flexible, Binary.Commutative,
    Binary.Centerless, Binary.Anticommutative, Binary.LeftAnticommutative,
    Binary.RightAnticommutative, Binary.Absorbant, Binary.LeftAbsorbant, Binary.RightAbsorbant,
    Binary.Idempotent, Binary.Conservative, Binary.Unipotent, Binary.LeftZeropotent,
    Binary.RightZeropotent, Binary.LeftUnar, Binary.RightUnar, Binary.LeftZero,
    Binary.RightZero, Binary.LeftAutodistributive, Binary.RightAutodistributive, Binary.Moufang,
    Binary.LeftAlternative, Binary.RightAlternative, Binary.LeftSemimedial,
    Binary.RightSemimedial, Binary.Medial, Binary.JordanIdentity, Binary.Central,
    Binary.LeftDivisible, Binary.RightDivisible, Pair.LeftDistributive, Pair.RightDistributive,
    Pair.Absorptive, Pair.Modular, Pair.Annihilating, Pair.Anticommutative,
    Pair.NonZeroInversible, Pair.NonTrivial, Pair.NoZeroDivisors, Pair.Complemented,
    Endorelation.Universal, Endorelation.Empty, Endorelation.Identity,
    Endorelation.AntiIdentity, Endorelation.Reflexive, Endorelation.AntiReflexive,
    Endorelation.Coreflexive, Endorelation.AntiCoreflexive, Endorelation.LeftQuasiReflexive,
    Endorelation.RightQuasiReflexive, Endorelation.Symmetric, Endorelation.Asymmetric,
    Endorelation.AntiSymmetric, Endorelation.AntiAsymmetric, Endorelation.Transitive,
    Endorelation.AntiTransitive, Endorelation.Cotransitive, Endorelation.QuasiTransitive,
    Endorelation.TransitivityOfIncomparability, Endorelation.LeftTotal, Endorelation.RightTotal,
    Endorelation.LeftUnique, Endorelation.RightUnique, Endorelation.LeftEuclidean,
    Endorelation.RightEuclidean, Endorelation.Difunctional, Endorelation.DownwardDirected,
    Endorelation.UpwardDirected, Endorelation.Dense, Endorelation.Complete,
    Endorelation.Comparable, Endorelation.Incomparable, Endorelation.Trichotomous,
    Endorelation.Ferrers, Endorelation.Semitransitive, Endorelation.HasLeast,
    Endorelation.HasGreatest, Unary.WellDefined, Unary.Closed, Unary.HasFixedPoint,
    Unary.Identity, Unary.AntiIdentity, Unary.Constant, Unary.Involutive, Unary.Idempotent,
    Unary.Unipotent, Unary.Injective, Unary.Surjective,
    Unique, forall_set, exists_set, of_inj, of_union, of_inter, of_diff, of_compl, of_symmDiff, of_subset,
    of_ssubset, ne_eq, id]
  decide))

end Odbas.Subsets
