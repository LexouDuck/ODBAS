import Odbas
import Proofs.endorelation.square_matrix.eq

/-! (ℝ^{3×3}, =) -/

namespace endorelation.matrix_3.eq
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.universal 3

theorem empty :
    ¬ Endorelation.Empty ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.empty 3

theorem identity :
    Endorelation.Identity ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.identity 3

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.anti_identity 3

theorem reflexive :
    Endorelation.Reflexive ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.reflexive 3

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.anti_reflexive 3

theorem coreflexive :
    Endorelation.Coreflexive ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.coreflexive 3

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.anti_coreflexive 3

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.left_quasi_reflexive 3

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.right_quasi_reflexive 3

theorem symmetric :
    Endorelation.Symmetric ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.symmetric 3

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.asymmetric 3

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.anti_symmetric 3

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.anti_asymmetric 3

theorem transitive :
    Endorelation.Transitive ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.transitive 3

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.anti_transitive 3

theorem cotransitive :
    ¬ Endorelation.Cotransitive ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.cotransitive 3

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.quasi_transitive 3

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.transitivity_of_incomparability 3

theorem well_founded :
    ¬ Endorelation.WellFounded ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.well_founded 3

theorem left_total :
    Endorelation.LeftTotal ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.left_total 3

theorem right_total :
    Endorelation.RightTotal ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.right_total 3

theorem left_unique :
    Endorelation.LeftUnique ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.left_unique 3

theorem right_unique :
    Endorelation.RightUnique ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.right_unique 3

theorem left_euclidean :
    Endorelation.LeftEuclidean ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.left_euclidean 3

theorem right_euclidean :
    Endorelation.RightEuclidean ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.right_euclidean 3

theorem downward_directed :
    ¬ Endorelation.DownwardDirected ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.downward_directed 3

theorem upward_directed :
    ¬ Endorelation.UpwardDirected ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.upward_directed 3

theorem difunctional :
    Endorelation.Difunctional ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.difunctional 3

theorem dense :
    Endorelation.Dense ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.dense 3

theorem complete :
    ¬ Endorelation.Complete ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.complete 3

theorem comparable :
    ¬ Endorelation.Comparable ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.comparable 3

theorem incomparable :
    ¬ Endorelation.Incomparable ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.incomparable 3

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.trichotomous 3

theorem ferrers :
    ¬ Endorelation.Ferrers ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.ferrers 3

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.semitransitive 3

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.has_increasing_pair 3

theorem has_least :
    ¬ Endorelation.HasLeast ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.has_least 3

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.has_greatest 3

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.subsets_have_least 3

theorem set_like :
    Endorelation.SetLike ((· = ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.eq.set_like 3

end endorelation.matrix_3.eq
