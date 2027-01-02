import Odbas
import Proofs.endorelation.square_matrix.eq

/-! (ℝ^{2×2}, =) -/

namespace endorelation.matrix_2.eq
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.universal 2

theorem empty :
    ¬ Endorelation.Empty ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.empty 2

theorem identity :
    Endorelation.Identity ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.identity 2

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.anti_identity 2

theorem reflexive :
    Endorelation.Reflexive ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.reflexive 2

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.anti_reflexive 2

theorem coreflexive :
    Endorelation.Coreflexive ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.coreflexive 2

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.anti_coreflexive 2

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.left_quasi_reflexive 2

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.right_quasi_reflexive 2

theorem symmetric :
    Endorelation.Symmetric ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.symmetric 2

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.asymmetric 2

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.anti_symmetric 2

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.anti_asymmetric 2

theorem transitive :
    Endorelation.Transitive ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.transitive 2

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.anti_transitive 2

theorem cotransitive :
    ¬ Endorelation.Cotransitive ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.cotransitive 2

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.quasi_transitive 2

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.transitivity_of_incomparability 2

theorem well_founded :
    ¬ Endorelation.WellFounded ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.well_founded 2

theorem left_total :
    Endorelation.LeftTotal ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.left_total 2

theorem right_total :
    Endorelation.RightTotal ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.right_total 2

theorem left_unique :
    Endorelation.LeftUnique ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.left_unique 2

theorem right_unique :
    Endorelation.RightUnique ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.right_unique 2

theorem left_euclidean :
    Endorelation.LeftEuclidean ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.left_euclidean 2

theorem right_euclidean :
    Endorelation.RightEuclidean ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.right_euclidean 2

theorem downward_directed :
    ¬ Endorelation.DownwardDirected ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.downward_directed 2

theorem upward_directed :
    ¬ Endorelation.UpwardDirected ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.upward_directed 2

theorem difunctional :
    Endorelation.Difunctional ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.difunctional 2

theorem dense :
    Endorelation.Dense ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.dense 2

theorem complete :
    ¬ Endorelation.Complete ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.complete 2

theorem comparable :
    ¬ Endorelation.Comparable ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.comparable 2

theorem incomparable :
    ¬ Endorelation.Incomparable ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.incomparable 2

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.trichotomous 2

theorem ferrers :
    ¬ Endorelation.Ferrers ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.ferrers 2

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.semitransitive 2

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.has_increasing_pair 2

theorem has_least :
    ¬ Endorelation.HasLeast ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.has_least 2

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.has_greatest 2

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.subsets_have_least 2

theorem set_like :
    Endorelation.SetLike ((· = ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.eq.set_like 2

end endorelation.matrix_2.eq
