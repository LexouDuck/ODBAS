import Odbas.Between
import Odbas.LineFacts
import Odbas.LineJoins
import Odbas.Moves

/-! (ℒ(H²), ⫴̸) -/

namespace endorelation.plane_hyperbolic.not_limiting_parallel
open Odbas Odbas.Lines

private noncomputable def m :=
  Lines.undirected (κ := -1) Lines.npar_comm Lines.npar_reverse

theorem anti_reflexive :
    Endorelation.AntiReflexive (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.antiReflexive m Lines.npar_irrefl

theorem coreflexive :
    ¬ Endorelation.Coreflexive (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_coreflexive m east north (by lines) (by distinct) (by distinct)

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_antiIdentity m east limit (by lines) (by distinct) (by distinct)

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_leftQuasiReflexive m Lines.npar_irrefl east north (by lines)

theorem symmetric :
    Endorelation.Symmetric (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.symmetric m

theorem transitive :
    ¬ Endorelation.Transitive (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_transitive m east north east (by lines) (by lines) (by lines)

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_antiTransitive m east north steep (by lines) (by lines) (by lines)

theorem cotransitive :
    ¬ Endorelation.Cotransitive (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_cotransitive m east limit north (by lines) (by lines) (by lines)

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_transitivityOfIncomparability m east limit north (by lines) (by lines) (by lines)

theorem left_total :
    Endorelation.LeftTotal (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.leftTotal m Lines.npar_exists

theorem left_unique :
    ¬ Endorelation.LeftUnique (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_leftUnique m east north steep (by lines) (by lines) (by distinct) (by distinct)

theorem dense :
    Endorelation.Dense (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.dense m Lines.npar_between

theorem complete :
    ¬ Endorelation.Complete (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_complete m east limit (by lines) (by distinct) (by distinct)

theorem ferrers :
    ¬ Endorelation.Ferrers (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_ferrers m east north north east (by lines) (by lines) (by lines) (by lines)

theorem semitransitive :
    ¬ Endorelation.Semitransitive (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_semitransitive m east north east east (by lines) (by lines) (by lines) (by lines)

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_hasIncreasingPair m Lines.npar_irrefl east

theorem has_least :
    ¬ Endorelation.HasLeast (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_hasLeast m fun a => ⟨a, Lines.npar_irrefl a⟩

theorem has_greatest :
    ¬ Endorelation.HasGreatest (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_hasGreatest m fun a => ⟨a, Lines.npar_irrefl a⟩

theorem set_like :
    Endorelation.SetLike (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  (Lines.undirected Lines.npar_comm Lines.npar_reverse).not_locallyFinite Lines.acutes Lines.acutes_apart Lines.acutes_npar

theorem homogeneous :
    Endorelation.Homogeneous (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Moves.undirected fun _ _ _ _ h => by rw [Line.NotParallel, Line.Parallel, h, Line.NotParallel, Line.Parallel]

theorem downward_directed :
    Endorelation.DownwardDirected (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.downwardDirected (Lines.undirected (κ := -1) Lines.npar_comm Lines.npar_reverse) LineJoins.npar_far

theorem upward_directed :
    Endorelation.UpwardDirected (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  LineJoins.upwardDirected (Lines.undirected (κ := -1) Lines.npar_comm Lines.npar_reverse) LineJoins.npar_far

end endorelation.plane_hyperbolic.not_limiting_parallel
