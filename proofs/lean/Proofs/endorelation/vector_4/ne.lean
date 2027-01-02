import Odbas
import Proofs.endorelation.vector.ne

/-! (ℝ⁴, ≠) -/

namespace endorelation.vector_4.ne
open Odbas

theorem universal : ¬ Endorelation.Universal ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.universal 4

theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.empty 4

theorem identity : ¬ Endorelation.Identity ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.identity 4

theorem anti_identity : Endorelation.AntiIdentity ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.anti_identity 4

theorem reflexive : ¬ Endorelation.Reflexive ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.reflexive 4

theorem anti_reflexive : Endorelation.AntiReflexive ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.anti_reflexive 4

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.coreflexive 4

theorem anti_coreflexive : Endorelation.AntiCoreflexive ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.anti_coreflexive 4

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.left_quasi_reflexive 4

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.right_quasi_reflexive 4

theorem symmetric : Endorelation.Symmetric ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.symmetric 4

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.asymmetric 4

theorem anti_symmetric : ¬ Endorelation.AntiSymmetric ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.anti_symmetric 4

theorem anti_asymmetric : Endorelation.AntiAsymmetric ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.anti_asymmetric 4

theorem transitive : ¬ Endorelation.Transitive ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.transitive 4

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.anti_transitive 4

theorem cotransitive : Endorelation.Cotransitive ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.cotransitive 4

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.quasi_transitive 4

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.transitivity_of_incomparability 4

theorem well_founded : ¬ Endorelation.WellFounded ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.well_founded 4

theorem left_total : Endorelation.LeftTotal ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.left_total 4

theorem right_total : Endorelation.RightTotal ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.right_total 4

theorem left_unique : ¬ Endorelation.LeftUnique ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.left_unique 4

theorem right_unique : ¬ Endorelation.RightUnique ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.right_unique 4

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.left_euclidean 4

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.right_euclidean 4

theorem downward_directed :
    Endorelation.DownwardDirected ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.downward_directed 4

theorem upward_directed : Endorelation.UpwardDirected ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.upward_directed 4

theorem difunctional : ¬ Endorelation.Difunctional ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.difunctional 4

theorem dense : Endorelation.Dense ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.dense 4

theorem complete : Endorelation.Complete ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.complete 4

theorem comparable : ¬ Endorelation.Comparable ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.comparable 4

theorem incomparable : ¬ Endorelation.Incomparable ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.incomparable 4

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.trichotomous 4

theorem ferrers : ¬ Endorelation.Ferrers ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.ferrers 4

theorem semitransitive : ¬ Endorelation.Semitransitive ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.semitransitive 4

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.has_increasing_pair 4

theorem has_least : ¬ Endorelation.HasLeast ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.has_least 4

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.has_greatest 4

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.subsets_have_least 4

theorem set_like : Endorelation.SetLike ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.set_like 4

theorem many_to_many : Endorelation.ManyToMany ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.many_to_many 4

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ≠ ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop) :=
  endorelation.vector.ne.locally_finite 4

end endorelation.vector_4.ne
