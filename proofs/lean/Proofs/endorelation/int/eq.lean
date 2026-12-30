import Odbas

/-! (ℤ, =) -/

namespace endorelation.int.eq
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· = ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem empty : ¬ Empty ((· = ·) : Int → Int → Prop) := fun h => absurd (h 0 0) (by decide)
theorem identity : Identity ((· = ·) : Int → Int → Prop) := by intros; grind
theorem anti_identity : ¬ AntiIdentity ((· = ·) : Int → Int → Prop) := by grind
theorem reflexive : Reflexive ((· = ·) : Int → Int → Prop) := by intros; grind
theorem anti_reflexive : ¬ AntiReflexive ((· = ·) : Int → Int → Prop) := by grind
theorem coreflexive : Coreflexive ((· = ·) : Int → Int → Prop) := by intros; grind
theorem anti_coreflexive : ¬ AntiCoreflexive ((· = ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem left_quasi_reflexive : LeftQuasiReflexive ((· = ·) : Int → Int → Prop) := by intros; grind
theorem right_quasi_reflexive : RightQuasiReflexive ((· = ·) : Int → Int → Prop) :=
  by intros; grind
theorem symmetric : Symmetric ((· = ·) : Int → Int → Prop) := by intros; grind
theorem asymmetric : ¬ Asymmetric ((· = ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem anti_symmetric : AntiSymmetric ((· = ·) : Int → Int → Prop) := by intros; grind
theorem anti_asymmetric : ¬ AntiAsymmetric ((· = ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem transitive : Transitive ((· = ·) : Int → Int → Prop) := by intros; grind
theorem anti_transitive : ¬ AntiTransitive ((· = ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0 0) (by decide)
theorem cotransitive : ¬ Cotransitive ((· = ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1 0) (by decide)
theorem quasi_transitive : QuasiTransitive ((· = ·) : Int → Int → Prop) := by intros; grind
theorem transitivity_of_incomparability : ¬ TransitivityOfIncomparability ((· = ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1 0) (by decide)
theorem left_total : LeftTotal ((· = ·) : Int → Int → Prop) := by intros; grind
theorem right_total : RightTotal ((· = ·) : Int → Int → Prop) := by intros; grind
theorem left_unique : LeftUnique ((· = ·) : Int → Int → Prop) := by intros; grind
theorem right_unique : RightUnique ((· = ·) : Int → Int → Prop) := by intros; grind
theorem left_euclidean : LeftEuclidean ((· = ·) : Int → Int → Prop) := by intros; grind
theorem right_euclidean : RightEuclidean ((· = ·) : Int → Int → Prop) := by intros; grind
theorem dense : Dense ((· = ·) : Int → Int → Prop) := by intros; grind
theorem complete : ¬ Complete ((· = ·) : Int → Int → Prop) := fun h => absurd (h 0 1) (by decide)
theorem comparable : ¬ Comparable ((· = ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem incomparable : ¬ Incomparable ((· = ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem trichotomous : ¬ Trichotomous ((· = ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem ferrers : ¬ Ferrers ((· = ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0 1 1) (by decide)
theorem semitransitive : ¬ Semitransitive ((· = ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0 0 1) (by decide)
theorem difunctional : Difunctional ((· = ·) : Int → Int → Prop) := by intros; grind

theorem downward_directed : ¬ Endorelation.DownwardDirected ((· = ·) : Int → Int → Prop) :=
  fun h => by obtain ⟨x, h0, h1⟩ := h 0 1; omega

theorem upward_directed : ¬ Endorelation.UpwardDirected ((· = ·) : Int → Int → Prop) :=
  fun h => by obtain ⟨x, h0, h1⟩ := h 0 1; omega

theorem has_least : ¬ Endorelation.HasLeast ((· = ·) : Int → Int → Prop) :=
  fun ⟨m, h⟩ => by have := h 0; have := h 1; omega

theorem has_greatest : ¬ Endorelation.HasGreatest ((· = ·) : Int → Int → Prop) :=
  fun ⟨m, h⟩ => by have := h 0; have := h 1; omega

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· = ·) : Int → Int → Prop) :=
  fun h => by
  obtain ⟨i, j, l, e⟩ := h Int.ofNat
  have : (i : Int) = j := e
  omega

theorem set_like : Endorelation.SetLike ((· = ·) : Int → Int → Prop) := Endorelation.setLike _

-- Not proved here, though the rules may settle it: well-founded, downward-directed, has-increasing-pair, has-least, has-greatest, subsets-have-least

end endorelation.int.eq
