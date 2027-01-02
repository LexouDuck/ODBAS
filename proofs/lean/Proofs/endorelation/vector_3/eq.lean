import Odbas
import Proofs.endorelation.vector.eq

/-! (ℝ³, =) -/

namespace endorelation.vector_3.eq
open Odbas

theorem universal : ¬ Endorelation.Universal ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.universal 3

theorem empty : ¬ Endorelation.Empty ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.empty 3

theorem identity : Endorelation.Identity ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.identity 3

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.anti_identity 3

theorem reflexive : Endorelation.Reflexive ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.reflexive 3

theorem anti_reflexive : ¬ Endorelation.AntiReflexive ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.anti_reflexive 3

theorem coreflexive : Endorelation.Coreflexive ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.coreflexive 3

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.anti_coreflexive 3

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.left_quasi_reflexive 3

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.right_quasi_reflexive 3

theorem symmetric : Endorelation.Symmetric ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.symmetric 3

theorem asymmetric : ¬ Endorelation.Asymmetric ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.asymmetric 3

theorem anti_symmetric : Endorelation.AntiSymmetric ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.anti_symmetric 3

theorem anti_asymmetric : ¬ Endorelation.AntiAsymmetric ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.anti_asymmetric 3

theorem transitive : Endorelation.Transitive ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.transitive 3

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.anti_transitive 3

theorem cotransitive : ¬ Endorelation.Cotransitive ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.cotransitive 3

theorem quasi_transitive : Endorelation.QuasiTransitive ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.quasi_transitive 3

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.transitivity_of_incomparability 3

theorem well_founded : ¬ Endorelation.WellFounded ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.well_founded 3

theorem left_total : Endorelation.LeftTotal ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.left_total 3

theorem right_total : Endorelation.RightTotal ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.right_total 3

theorem left_unique : Endorelation.LeftUnique ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.left_unique 3

theorem right_unique : Endorelation.RightUnique ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.right_unique 3

theorem left_euclidean : Endorelation.LeftEuclidean ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.left_euclidean 3

theorem right_euclidean : Endorelation.RightEuclidean ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.right_euclidean 3

theorem downward_directed :
    ¬ Endorelation.DownwardDirected ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.downward_directed 3

theorem upward_directed : ¬ Endorelation.UpwardDirected ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.upward_directed 3

theorem difunctional : Endorelation.Difunctional ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.difunctional 3

theorem dense : Endorelation.Dense ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.dense 3

theorem complete : ¬ Endorelation.Complete ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.complete 3

theorem comparable : ¬ Endorelation.Comparable ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.comparable 3

theorem incomparable : ¬ Endorelation.Incomparable ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.incomparable 3

theorem trichotomous : ¬ Endorelation.Trichotomous ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.trichotomous 3

theorem ferrers : ¬ Endorelation.Ferrers ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.ferrers 3

theorem semitransitive : ¬ Endorelation.Semitransitive ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.semitransitive 3

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.has_increasing_pair 3

theorem has_least : ¬ Endorelation.HasLeast ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.has_least 3

theorem has_greatest : ¬ Endorelation.HasGreatest ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.has_greatest 3

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.subsets_have_least 3

theorem set_like : Endorelation.SetLike ((· = ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) :=
  endorelation.vector.eq.set_like 3

end endorelation.vector_3.eq
