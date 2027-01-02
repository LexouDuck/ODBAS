import Odbas
import Proofs.endorelation.square_matrix.ne

/-! (ℝ^{2×2}, ≠) -/

namespace endorelation.matrix_2.ne
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.universal 2

theorem empty :
    ¬ Endorelation.Empty ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.empty 2

theorem identity :
    ¬ Endorelation.Identity ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.identity 2

theorem anti_identity :
    Endorelation.AntiIdentity ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.anti_identity 2

theorem reflexive :
    ¬ Endorelation.Reflexive ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.reflexive 2

theorem anti_reflexive :
    Endorelation.AntiReflexive ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.anti_reflexive 2

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.coreflexive 2

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.anti_coreflexive 2

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.left_quasi_reflexive 2

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.right_quasi_reflexive 2

theorem symmetric :
    Endorelation.Symmetric ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.symmetric 2

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.asymmetric 2

theorem anti_symmetric :
    ¬ Endorelation.AntiSymmetric ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.anti_symmetric 2

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.anti_asymmetric 2

theorem transitive :
    ¬ Endorelation.Transitive ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.transitive 2

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.anti_transitive 2

theorem cotransitive :
    Endorelation.Cotransitive ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.cotransitive 2

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.quasi_transitive 2

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.transitivity_of_incomparability 2

theorem well_founded :
    ¬ Endorelation.WellFounded ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.well_founded 2

theorem left_total :
    Endorelation.LeftTotal ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.left_total 2

theorem right_total :
    Endorelation.RightTotal ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.right_total 2

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.left_unique 2

theorem right_unique :
    ¬ Endorelation.RightUnique ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.right_unique 2

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.left_euclidean 2

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.right_euclidean 2

theorem downward_directed :
    Endorelation.DownwardDirected ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.downward_directed 2

theorem upward_directed :
    Endorelation.UpwardDirected ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.upward_directed 2

theorem difunctional :
    ¬ Endorelation.Difunctional ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.difunctional 2

theorem dense :
    Endorelation.Dense ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.dense 2

theorem complete :
    Endorelation.Complete ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.complete 2

theorem comparable :
    ¬ Endorelation.Comparable ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.comparable 2

theorem incomparable :
    ¬ Endorelation.Incomparable ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.incomparable 2

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.trichotomous 2

theorem ferrers :
    ¬ Endorelation.Ferrers ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.ferrers 2

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.semitransitive 2

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.has_increasing_pair 2

theorem has_least :
    ¬ Endorelation.HasLeast ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.has_least 2

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.has_greatest 2

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.subsets_have_least 2

theorem set_like :
    Endorelation.SetLike ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.set_like 2

theorem many_to_many :
    Endorelation.ManyToMany ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.many_to_many 2

theorem locally_finite :
    ¬ Endorelation.LocallyFinite ((· ≠ ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop) :=
  endorelation.square_matrix.ne.locally_finite 2

end endorelation.matrix_2.ne
