import Odbas.Basic

/-! Properties of a relation `R` on a set `S`: the `endorelation` kind. -/

namespace Odbas.Endorelation
variable {S : Type u} (R : S → S → Prop)

abbrev Universal : Prop := ∀ a b, R a b
abbrev Empty : Prop := ∀ a b, ¬ R a b
abbrev Identity : Prop := ∀ a b, R a b ↔ a = b
abbrev AntiIdentity : Prop := ∀ a b, R a b ↔ a ≠ b
abbrev Reflexive : Prop := ∀ a, R a a
abbrev AntiReflexive : Prop := ∀ a, ¬ R a a
abbrev Coreflexive : Prop := ∀ a b, R a b → a = b
abbrev AntiCoreflexive : Prop := ∀ a b, R a b → a ≠ b
abbrev LeftQuasiReflexive : Prop := ∀ a b, R a b → R a a
abbrev RightQuasiReflexive : Prop := ∀ a b, R a b → R b b
abbrev QuasiReflexive : Prop := LeftQuasiReflexive R ∧ RightQuasiReflexive R
abbrev Symmetric : Prop := ∀ a b, R a b → R b a
abbrev Asymmetric : Prop := ∀ a b, R a b → ¬ R b a
abbrev AntiSymmetric : Prop := ∀ a b, R a b → R b a → a = b
abbrev AntiAsymmetric : Prop := ∀ a b, R a b → R b a → a ≠ b
abbrev Transitive : Prop := ∀ a b c, R a b → R b c → R a c
abbrev AntiTransitive : Prop := ∀ a b c, R a b → R b c → ¬ R a c
abbrev Cotransitive : Prop := ∀ a b c, R a c → R a b ∨ R b c
abbrev QuasiTransitive : Prop :=
  ∀ a b c, R a b → R b c → ¬ R b a → ¬ R c b → R a c ∧ ¬ R c a
abbrev TransitivityOfIncomparability : Prop :=
  ∀ a b c, ¬ R a b ∧ ¬ R b a → ¬ R b c ∧ ¬ R c b → ¬ R a c ∧ ¬ R c a
abbrev WellFounded : Prop :=
  ∀ Z : S → Prop, (∃ x, Z x) → ∃ m, Z m ∧ ∀ n, Z n → ¬ R n m
abbrev LeftTotal : Prop := ∀ a, ∃ x, R a x
abbrev RightTotal : Prop := ∀ a, ∃ x, R x a
abbrev LeftUnique : Prop := ∀ a b c, R a b → R c b → a = c
abbrev RightUnique : Prop := ∀ a b c, R a b → R a c → b = c
abbrev LeftEuclidean : Prop := ∀ a b c, R b a → R c a → R b c
abbrev RightEuclidean : Prop := ∀ a b c, R a b → R a c → R b c
abbrev DownwardDirected : Prop := ∀ a b, ∃ x, R x a ∧ R x b
abbrev UpwardDirected : Prop := ∀ a b, ∃ x, R a x ∧ R b x
abbrev Difunctional : Prop := ∀ a b c d, R a b → R c b → R c d → R a d
abbrev Dense : Prop := ∀ a b, R a b → ∃ x, R a x ∧ R x b
abbrev Complete : Prop := ∀ a b, a ≠ b → R a b ∨ R b a
abbrev Comparable : Prop := ∀ a b, R a b ∨ R b a
abbrev Incomparable : Prop := ∀ a b, ¬ (R a b ∨ R b a)
/-- Exactly one of `a ○ b`, `b ○ a`, `a = b`. -/
abbrev Trichotomous : Prop := ∀ a b,
  (R a b ∧ ¬ R b a ∧ a ≠ b) ∨ (¬ R a b ∧ R b a ∧ a ≠ b) ∨ (¬ R a b ∧ ¬ R b a ∧ a = b)
abbrev Ferrers : Prop := ∀ a b c d, R a b → R c d → R a d ∨ R c b
abbrev Semitransitive : Prop := ∀ a b c d, R a b → R b c → R a d ∨ R d c
abbrev HasIncreasingPair : Prop := ∀ x : Nat → S, ∃ i j, i < j ∧ R (x i) (x j)
/-- Whatever operation is applied to elements which are related one by one. -/
abbrev Compatible : Prop := ∀ (n : Nat) (μ : (Fin n → S) → S) (x y : Fin n → S),
  (∀ i, R (x i) (y i)) → R (μ x) (μ y)
/-- What is related to `a` can be numbered by the elements of a set: in Lean, `Type` holds the sets,
and proper classes such as that of all sets are in `Type 1`. -/
abbrev SetLike : Prop :=
  ∀ a, ∃ (T : Type) (f : {x // R x a} → T), ∀ x y, f x = f y → x = y
/-- This always holds on a set. -/
theorem setLike {S : Type} (R : S → S → Prop) : SetLike R := fun _ => ⟨_, id, fun _ _ h => h⟩
abbrev HasLeast : Prop := ∃ m, ∀ a, R m a
abbrev HasGreatest : Prop := ∃ m, ∀ a, R a m
abbrev SubsetsHaveLeast : Prop :=
  ∀ Z : S → Prop, (∃ x, Z x) → ∃ m, Z m ∧ ∀ n, Z n → R m n

abbrev OneToOne : Prop := LeftUnique R ∧ RightUnique R
abbrev OneToMany : Prop := LeftUnique R ∧ ¬ RightUnique R
abbrev ManyToOne : Prop := ¬ LeftUnique R ∧ RightUnique R
abbrev ManyToMany : Prop := ¬ LeftUnique R ∧ ¬ RightUnique R
abbrev Function : Prop := RightUnique R ∧ LeftTotal R
abbrev Injection : Prop := Function R ∧ LeftUnique R
abbrev Surjection : Prop := Function R ∧ RightTotal R
abbrev Bijection : Prop := Injection R ∧ Surjection R
abbrev Preorder : Prop := Reflexive R ∧ Transitive R
abbrev LowerBounded : Prop := Preorder R ∧ HasLeast R
abbrev UpperBounded : Prop := Preorder R ∧ HasGreatest R
abbrev Bounded : Prop := LowerBounded R ∧ UpperBounded R
abbrev Equivalence : Prop := Preorder R ∧ Symmetric R
abbrev PartialEquivalence : Prop := Symmetric R ∧ Transitive R
abbrev PartialOrder : Prop := Preorder R ∧ AntiSymmetric R
abbrev StrictPartialOrder : Prop := AntiReflexive R ∧ Asymmetric R ∧ Transitive R
abbrev StrictWeakOrder : Prop := StrictPartialOrder R ∧ TransitivityOfIncomparability R
abbrev StrictTotalOrder : Prop := StrictPartialOrder R ∧ Complete R
abbrev WeakOrder : Prop := Preorder R ∧ Comparable R
abbrev TotalOrder : Prop := PartialOrder R ∧ Comparable R
abbrev IntervalOrder : Prop := AntiReflexive R ∧ Ferrers R
abbrev Semiorder : Prop := AntiReflexive R ∧ Ferrers R ∧ Semitransitive R
abbrev WellOrder : Prop := TotalOrder R ∧ SubsetsHaveLeast R
abbrev WellQuasiOrder : Prop := Preorder R ∧ HasIncreasingPair R
abbrev WellPartialOrder : Prop := PartialOrder R ∧ HasIncreasingPair R
abbrev Prewellordering : Prop := WeakOrder R ∧ SubsetsHaveLeast R

/-! Two properties that were listed twice, under other names and written otherwise. -/

/-- "orderable" is asymmetric: P ⇒ ¬Q says that P and Q are not both true. -/
example : Asymmetric R ↔ ∀ a b, ¬ (R a b ∧ R b a) :=
  ⟨fun h a b ⟨ab, ba⟩ => h a b ab ba, fun h a b ab ba => h a b ⟨ab, ba⟩⟩
/-- "pseudo-antisymmetry" is complete: each statement is the contrapositive of the other. -/
example : Complete R ↔ ∀ a b, ¬ (R a b ∨ R b a) → a = b :=
  ⟨fun h a b n => Classical.byContradiction fun e => n (h a b e),
    fun h a b e => Classical.byContradiction fun n => e (h a b n)⟩

/-- An endless sequence with values in a list has the same one twice. -/
theorem twice (all : List S) (x : Nat → S) (h : ∀ i, x i ∈ all) : ∃ i j, i < j ∧ x i = x j := by
  induction all generalizing x with
  | nil => exact nomatch h 0
  | cons a rest ih =>
    by_cases k : ∃ i, x i = a
    · obtain ⟨i, hi⟩ := k
      by_cases l : ∃ j, x (i + 1 + j) = a
      · obtain ⟨j, hj⟩ := l; exact ⟨i, i + 1 + j, by omega, hi.trans hj.symm⟩
      · obtain ⟨j, k, lt, e⟩ := ih (fun j => x (i + 1 + j)) fun j =>
          (List.mem_cons.mp (h _)).resolve_left fun e => l ⟨j, e⟩
        exact ⟨_, _, by omega, e⟩
    · exact ih x fun i => (List.mem_cons.mp (h i)).resolve_left fun e => k ⟨i, e⟩
theorem hasIncreasingPair_of_all {R : S → S → Prop} (all : List S) (complete : ∀ x, x ∈ all)
    (refl : ∀ x, R x x) : HasIncreasingPair R := fun x =>
  let ⟨i, j, lt, e⟩ := twice all x fun i => complete (x i)
  ⟨i, j, lt, e ▸ refl (x i)⟩

end Odbas.Endorelation
