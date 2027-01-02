import Odbas
import Proofs.endorelation.vector.ne

/-! (ℝ², ≠) -/

namespace endorelation.vector_2.ne
open Odbas

theorem universal : ¬ Endorelation.Universal ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.universal 2

theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.empty 2

theorem identity : ¬ Endorelation.Identity ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.identity 2

theorem anti_identity : Endorelation.AntiIdentity ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.anti_identity 2

theorem reflexive : ¬ Endorelation.Reflexive ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.reflexive 2

theorem anti_reflexive : Endorelation.AntiReflexive ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.anti_reflexive 2

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.coreflexive 2

theorem anti_coreflexive : Endorelation.AntiCoreflexive ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.anti_coreflexive 2

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.left_quasi_reflexive 2

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.right_quasi_reflexive 2

theorem symmetric : Endorelation.Symmetric ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.symmetric 2

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.asymmetric 2

theorem anti_symmetric : ¬ Endorelation.AntiSymmetric ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.anti_symmetric 2

theorem anti_asymmetric : Endorelation.AntiAsymmetric ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.anti_asymmetric 2

theorem transitive : ¬ Endorelation.Transitive ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.transitive 2

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.anti_transitive 2

theorem cotransitive : Endorelation.Cotransitive ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.cotransitive 2

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.quasi_transitive 2

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.transitivity_of_incomparability 2

theorem well_founded : ¬ Endorelation.WellFounded ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.well_founded 2

theorem left_total : Endorelation.LeftTotal ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.left_total 2

theorem right_total : Endorelation.RightTotal ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.right_total 2

theorem left_unique : ¬ Endorelation.LeftUnique ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.left_unique 2

theorem right_unique : ¬ Endorelation.RightUnique ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.right_unique 2

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.left_euclidean 2

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.right_euclidean 2

theorem downward_directed :
    Endorelation.DownwardDirected ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.downward_directed 2

theorem upward_directed : Endorelation.UpwardDirected ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.upward_directed 2

theorem difunctional : ¬ Endorelation.Difunctional ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.difunctional 2

theorem dense : Endorelation.Dense ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.dense 2

theorem complete : Endorelation.Complete ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.complete 2

theorem comparable : ¬ Endorelation.Comparable ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.comparable 2

theorem incomparable : ¬ Endorelation.Incomparable ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.incomparable 2

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.trichotomous 2

theorem ferrers : ¬ Endorelation.Ferrers ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.ferrers 2

theorem semitransitive : ¬ Endorelation.Semitransitive ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.semitransitive 2

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.has_increasing_pair 2

theorem has_least : ¬ Endorelation.HasLeast ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.has_least 2

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.has_greatest 2

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.subsets_have_least 2

theorem set_like : Endorelation.SetLike ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.set_like 2

theorem many_to_many : Endorelation.ManyToMany ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.many_to_many 2

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ≠ ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.ne.locally_finite 2

end endorelation.vector_2.ne
