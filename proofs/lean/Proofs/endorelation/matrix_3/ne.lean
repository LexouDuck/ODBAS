import Odbas
import Proofs.endorelation.square_matrix.ne

/-! (ℝ^{3×3}, ≠) -/

namespace endorelation.matrix_3.ne
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.universal 3

theorem empty :
    ¬ Endorelation.Empty ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.empty 3

theorem identity :
    ¬ Endorelation.Identity ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.identity 3

theorem anti_identity :
    Endorelation.AntiIdentity ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.anti_identity 3

theorem reflexive :
    ¬ Endorelation.Reflexive ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.reflexive 3

theorem anti_reflexive :
    Endorelation.AntiReflexive ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.anti_reflexive 3

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.coreflexive 3

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.anti_coreflexive 3

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.left_quasi_reflexive 3

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.right_quasi_reflexive 3

theorem symmetric :
    Endorelation.Symmetric ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.symmetric 3

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.asymmetric 3

theorem anti_symmetric :
    ¬ Endorelation.AntiSymmetric ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.anti_symmetric 3

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.anti_asymmetric 3

theorem transitive :
    ¬ Endorelation.Transitive ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.transitive 3

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.anti_transitive 3

theorem cotransitive :
    Endorelation.Cotransitive ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.cotransitive 3

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.quasi_transitive 3

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.transitivity_of_incomparability 3

theorem well_founded :
    ¬ Endorelation.WellFounded ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.well_founded 3

theorem left_total :
    Endorelation.LeftTotal ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.left_total 3

theorem right_total :
    Endorelation.RightTotal ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.right_total 3

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.left_unique 3

theorem right_unique :
    ¬ Endorelation.RightUnique ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.right_unique 3

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.left_euclidean 3

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.right_euclidean 3

theorem downward_directed :
    Endorelation.DownwardDirected ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.downward_directed 3

theorem upward_directed :
    Endorelation.UpwardDirected ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.upward_directed 3

theorem difunctional :
    ¬ Endorelation.Difunctional ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.difunctional 3

theorem dense :
    Endorelation.Dense ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.dense 3

theorem complete :
    Endorelation.Complete ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.complete 3

theorem comparable :
    ¬ Endorelation.Comparable ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.comparable 3

theorem incomparable :
    ¬ Endorelation.Incomparable ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.incomparable 3

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.trichotomous 3

theorem ferrers :
    ¬ Endorelation.Ferrers ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.ferrers 3

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.semitransitive 3

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.has_increasing_pair 3

theorem has_least :
    ¬ Endorelation.HasLeast ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.has_least 3

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.has_greatest 3

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.subsets_have_least 3

theorem set_like :
    Endorelation.SetLike ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.set_like 3

theorem many_to_many :
    Endorelation.ManyToMany ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.many_to_many 3

theorem locally_finite :
    ¬ Endorelation.LocallyFinite ((· ≠ ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Prop) :=
  endorelation.square_matrix.ne.locally_finite 3

end endorelation.matrix_3.ne
