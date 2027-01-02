import Odbas
import Proofs.endorelation.vector.eq

/-! (ℝ⁵, =) -/

namespace endorelation.vector_5.eq
open Odbas

theorem universal : ¬ Endorelation.Universal ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.universal 5

theorem empty : ¬ Endorelation.Empty ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.empty 5

theorem identity : Endorelation.Identity ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.identity 5

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.anti_identity 5

theorem reflexive : Endorelation.Reflexive ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.reflexive 5

theorem anti_reflexive : ¬ Endorelation.AntiReflexive ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.anti_reflexive 5

theorem coreflexive : Endorelation.Coreflexive ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.coreflexive 5

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.anti_coreflexive 5

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.left_quasi_reflexive 5

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.right_quasi_reflexive 5

theorem symmetric : Endorelation.Symmetric ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.symmetric 5

theorem asymmetric : ¬ Endorelation.Asymmetric ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.asymmetric 5

theorem anti_symmetric : Endorelation.AntiSymmetric ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.anti_symmetric 5

theorem anti_asymmetric : ¬ Endorelation.AntiAsymmetric ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.anti_asymmetric 5

theorem transitive : Endorelation.Transitive ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.transitive 5

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.anti_transitive 5

theorem cotransitive : ¬ Endorelation.Cotransitive ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.cotransitive 5

theorem quasi_transitive : Endorelation.QuasiTransitive ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.quasi_transitive 5

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.transitivity_of_incomparability 5

theorem well_founded : ¬ Endorelation.WellFounded ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.well_founded 5

theorem left_total : Endorelation.LeftTotal ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.left_total 5

theorem right_total : Endorelation.RightTotal ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.right_total 5

theorem left_unique : Endorelation.LeftUnique ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.left_unique 5

theorem right_unique : Endorelation.RightUnique ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.right_unique 5

theorem left_euclidean : Endorelation.LeftEuclidean ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.left_euclidean 5

theorem right_euclidean : Endorelation.RightEuclidean ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.right_euclidean 5

theorem downward_directed :
    ¬ Endorelation.DownwardDirected ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.downward_directed 5

theorem upward_directed : ¬ Endorelation.UpwardDirected ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.upward_directed 5

theorem difunctional : Endorelation.Difunctional ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.difunctional 5

theorem dense : Endorelation.Dense ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.dense 5

theorem complete : ¬ Endorelation.Complete ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.complete 5

theorem comparable : ¬ Endorelation.Comparable ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.comparable 5

theorem incomparable : ¬ Endorelation.Incomparable ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.incomparable 5

theorem trichotomous : ¬ Endorelation.Trichotomous ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.trichotomous 5

theorem ferrers : ¬ Endorelation.Ferrers ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.ferrers 5

theorem semitransitive : ¬ Endorelation.Semitransitive ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.semitransitive 5

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.has_increasing_pair 5

theorem has_least : ¬ Endorelation.HasLeast ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.has_least 5

theorem has_greatest : ¬ Endorelation.HasGreatest ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.has_greatest 5

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.subsets_have_least 5

theorem set_like : Endorelation.SetLike ((· = ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop) :=
  endorelation.vector.eq.set_like 5

end endorelation.vector_5.eq
