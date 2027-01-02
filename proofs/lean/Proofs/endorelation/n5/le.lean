import Odbas
import Odbas.Listed
import Odbas.RelationMoves

/-! (N₅, ≤) -/

namespace endorelation.n5.le
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal (Odbas.rel Odbas.Pentagon.le) := by decide
theorem empty : ¬ Endorelation.Empty (Odbas.rel Odbas.Pentagon.le) := by decide
theorem identity : ¬ Identity (Odbas.rel Odbas.Pentagon.le) := by decide
theorem anti_identity : ¬ AntiIdentity (Odbas.rel Odbas.Pentagon.le) := by decide
theorem reflexive : Reflexive (Odbas.rel Odbas.Pentagon.le) := by decide
theorem anti_reflexive : ¬ AntiReflexive (Odbas.rel Odbas.Pentagon.le) := by decide
theorem coreflexive : ¬ Coreflexive (Odbas.rel Odbas.Pentagon.le) := by decide
theorem anti_coreflexive : ¬ AntiCoreflexive (Odbas.rel Odbas.Pentagon.le) := by decide
theorem left_quasi_reflexive : LeftQuasiReflexive (Odbas.rel Odbas.Pentagon.le) := by decide
theorem right_quasi_reflexive : RightQuasiReflexive (Odbas.rel Odbas.Pentagon.le) := by decide
theorem symmetric : ¬ Endorelation.Symmetric (Odbas.rel Odbas.Pentagon.le) := by decide
theorem asymmetric : ¬ Asymmetric (Odbas.rel Odbas.Pentagon.le) := by decide
theorem anti_symmetric : AntiSymmetric (Odbas.rel Odbas.Pentagon.le) := by decide
theorem anti_asymmetric : ¬ AntiAsymmetric (Odbas.rel Odbas.Pentagon.le) := by decide
theorem transitive : Transitive (Odbas.rel Odbas.Pentagon.le) := by decide
theorem anti_transitive : ¬ AntiTransitive (Odbas.rel Odbas.Pentagon.le) := by decide
theorem cotransitive : ¬ Cotransitive (Odbas.rel Odbas.Pentagon.le) := by decide
theorem quasi_transitive : QuasiTransitive (Odbas.rel Odbas.Pentagon.le) := by decide
theorem transitivity_of_incomparability : ¬ TransitivityOfIncomparability (Odbas.rel Odbas.Pentagon.le) :=
  by decide
theorem left_total : LeftTotal (Odbas.rel Odbas.Pentagon.le) := by decide
theorem right_total : RightTotal (Odbas.rel Odbas.Pentagon.le) := by decide
theorem left_unique : ¬ LeftUnique (Odbas.rel Odbas.Pentagon.le) := by decide
theorem right_unique : ¬ RightUnique (Odbas.rel Odbas.Pentagon.le) := by decide
theorem left_euclidean : ¬ LeftEuclidean (Odbas.rel Odbas.Pentagon.le) := by decide
theorem right_euclidean : ¬ RightEuclidean (Odbas.rel Odbas.Pentagon.le) := by decide
theorem difunctional : ¬ Difunctional (Odbas.rel Odbas.Pentagon.le) := by decide
theorem downward_directed : DownwardDirected (Odbas.rel Odbas.Pentagon.le) := by decide
theorem upward_directed : UpwardDirected (Odbas.rel Odbas.Pentagon.le) := by decide
theorem dense : Dense (Odbas.rel Odbas.Pentagon.le) := by decide
theorem complete : ¬ Complete (Odbas.rel Odbas.Pentagon.le) := by decide
theorem comparable : ¬ Comparable (Odbas.rel Odbas.Pentagon.le) := by decide
theorem incomparable : ¬ Incomparable (Odbas.rel Odbas.Pentagon.le) := by decide
theorem trichotomous : ¬ Trichotomous (Odbas.rel Odbas.Pentagon.le) := by decide
theorem ferrers : ¬ Ferrers (Odbas.rel Odbas.Pentagon.le) := by decide
theorem semitransitive : ¬ Semitransitive (Odbas.rel Odbas.Pentagon.le) := by decide
theorem has_least : HasLeast (Odbas.rel Odbas.Pentagon.le) := by decide
theorem has_greatest : HasGreatest (Odbas.rel Odbas.Pentagon.le) := by decide

theorem has_increasing_pair : Endorelation.HasIncreasingPair (Odbas.rel Odbas.Pentagon.le) :=
  hasIncreasingPair_of_all
  [.«0», .a, .b, .c, .«1»] (by decide) (by decide)

-- Not proved here, though the rules may settle it: well-founded, compatible, set-like, subsets-have-least

theorem locally_finite : Endorelation.LocallyFinite (Odbas.rel Odbas.Pentagon.le) :=
  fun _ _ => ⟨[.«0», .a, .b, .c, .«1»], fun x _ _ => by cases x <;> decide⟩

theorem dedekind_complete : Endorelation.DedekindComplete (Odbas.rel Odbas.Pentagon.le) :=
  Listed.dedekind_complete [.«0», .a, .b, .c, .«1»] (fun x => by cases x <;> decide) (by decide)

theorem has_joins : Endorelation.HasJoins (Odbas.rel Odbas.Pentagon.le) :=
  by decide

theorem has_meets : Endorelation.HasMeets (Odbas.rel Odbas.Pentagon.le) :=
  by decide

theorem set_like : Endorelation.SetLike (Odbas.rel Odbas.Pentagon.le) :=
  Endorelation.setLike _

theorem rigid : Endorelation.Rigid (Odbas.rel Odbas.Pentagon.le) :=
  fun f g ⟨_, _, r⟩ => by
  have middle (a b c : Pentagon) (_ : rel Pentagon.le a b) (_ : ¬ rel Pentagon.le b a) (_ : ¬ rel Pentagon.le a c) (_ : ¬ rel Pentagon.le c a)
      (_ : ¬ rel Pentagon.le b c) (_ : ¬ rel Pentagon.le c b) : a = .a ∧ b = .b ∧ c = .c := by
    cases a <;> cases b <;> cases c <;> first | exact ⟨rfl, rfl, rfl⟩ | (exact absurd ‹rel Pentagon.le _ _› (by decide)) | contradiction | (exfalso; revert ‹rel Pentagon.le _ _›; decide) | (exfalso; simp_all [rel, Pentagon.le])
  have m := middle (f .a) (f .b) (f .c) ((r .a .b).mp (by decide)) (fun h => absurd ((r .b .a).mpr h) (by decide))
    (fun h => absurd ((r .a .c).mpr h) (by decide)) (fun h => absurd ((r .c .a).mpr h) (by decide))
    (fun h => absurd ((r .b .c).mpr h) (by decide)) (fun h => absurd ((r .c .b).mpr h) (by decide))
  have low (x : Pentagon) : rel Pentagon.le x .a → rel Pentagon.le x .c → x = .«0» := by cases x <;> decide
  have high (x : Pentagon) : rel Pentagon.le .b x → rel Pentagon.le .c x → x = .«1» := by cases x <;> decide
  have l := low (f .«0») (m.1 ▸ (r .«0» .a).mp (by decide)) (m.2.2 ▸ (r .«0» .c).mp (by decide))
  have h := high (f .«1») (m.2.1 ▸ (r .b .«1»).mp (by decide)) (m.2.2 ▸ (r .c .«1»).mp (by decide))
  intro x; cases x
  exacts [l, m.1, m.2.1, m.2.2, h]

end endorelation.n5.le
