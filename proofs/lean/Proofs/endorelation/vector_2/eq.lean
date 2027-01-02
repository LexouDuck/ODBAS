import Odbas
import Proofs.endorelation.vector.eq

/-! (ℝ², =) -/

namespace endorelation.vector_2.eq
open Odbas

theorem universal : ¬ Endorelation.Universal ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.universal 2

theorem empty : ¬ Endorelation.Empty ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.empty 2

theorem identity : Endorelation.Identity ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.identity 2

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.anti_identity 2

theorem reflexive : Endorelation.Reflexive ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.reflexive 2

theorem anti_reflexive : ¬ Endorelation.AntiReflexive ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.anti_reflexive 2

theorem coreflexive : Endorelation.Coreflexive ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.coreflexive 2

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.anti_coreflexive 2

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.left_quasi_reflexive 2

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.right_quasi_reflexive 2

theorem symmetric : Endorelation.Symmetric ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.symmetric 2

theorem asymmetric : ¬ Endorelation.Asymmetric ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.asymmetric 2

theorem anti_symmetric : Endorelation.AntiSymmetric ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.anti_symmetric 2

theorem anti_asymmetric : ¬ Endorelation.AntiAsymmetric ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.anti_asymmetric 2

theorem transitive : Endorelation.Transitive ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.transitive 2

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.anti_transitive 2

theorem cotransitive : ¬ Endorelation.Cotransitive ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.cotransitive 2

theorem quasi_transitive : Endorelation.QuasiTransitive ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.quasi_transitive 2

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.transitivity_of_incomparability 2

theorem well_founded : ¬ Endorelation.WellFounded ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.well_founded 2

theorem left_total : Endorelation.LeftTotal ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.left_total 2

theorem right_total : Endorelation.RightTotal ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.right_total 2

theorem left_unique : Endorelation.LeftUnique ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.left_unique 2

theorem right_unique : Endorelation.RightUnique ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.right_unique 2

theorem left_euclidean : Endorelation.LeftEuclidean ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.left_euclidean 2

theorem right_euclidean : Endorelation.RightEuclidean ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.right_euclidean 2

theorem downward_directed :
    ¬ Endorelation.DownwardDirected ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.downward_directed 2

theorem upward_directed : ¬ Endorelation.UpwardDirected ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.upward_directed 2

theorem difunctional : Endorelation.Difunctional ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.difunctional 2

theorem dense : Endorelation.Dense ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.dense 2

theorem complete : ¬ Endorelation.Complete ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.complete 2

theorem comparable : ¬ Endorelation.Comparable ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.comparable 2

theorem incomparable : ¬ Endorelation.Incomparable ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.incomparable 2

theorem trichotomous : ¬ Endorelation.Trichotomous ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.trichotomous 2

theorem ferrers : ¬ Endorelation.Ferrers ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.ferrers 2

theorem semitransitive : ¬ Endorelation.Semitransitive ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.semitransitive 2

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.has_increasing_pair 2

theorem has_least : ¬ Endorelation.HasLeast ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.has_least 2

theorem has_greatest : ¬ Endorelation.HasGreatest ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.has_greatest 2

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.subsets_have_least 2

theorem set_like : Endorelation.SetLike ((· = ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) :=
  endorelation.vector.eq.set_like 2

end endorelation.vector_2.eq
