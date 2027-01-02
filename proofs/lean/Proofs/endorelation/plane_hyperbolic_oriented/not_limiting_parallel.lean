import Odbas.Between
import Odbas.LineFacts
import Odbas.LineJoins
import Odbas.Moves

/-! (ℒ⁺(H²), ⫴̸) -/

namespace endorelation.plane_hyperbolic_oriented.not_limiting_parallel
open Odbas Odbas.Lines

private noncomputable def m :=
  Lines.directed (κ := -1) Lines.npar_comm

theorem anti_reflexive :
    Endorelation.AntiReflexive (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.antiReflexive m Lines.npar_irrefl

theorem coreflexive :
    ¬ Endorelation.Coreflexive (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_coreflexive m east north (by lines) (by distinct) (by distinct)

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_antiIdentity m east limit (by lines) (by distinct) (by distinct)

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_leftQuasiReflexive m Lines.npar_irrefl east north (by lines)

theorem symmetric :
    Endorelation.Symmetric (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.symmetric m

theorem transitive :
    ¬ Endorelation.Transitive (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_transitive m east north east (by lines) (by lines) (by lines)

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_antiTransitive m east north steep (by lines) (by lines) (by lines)

theorem cotransitive :
    ¬ Endorelation.Cotransitive (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_cotransitive m east limit north (by lines) (by lines) (by lines)

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_transitivityOfIncomparability m east limit north (by lines) (by lines) (by lines)

theorem left_total :
    Endorelation.LeftTotal (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.leftTotal m Lines.npar_exists

theorem left_unique :
    ¬ Endorelation.LeftUnique (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_leftUnique m east north steep (by lines) (by lines) (by distinct) (by distinct)

theorem dense :
    Endorelation.Dense (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.dense m Lines.npar_between

theorem complete :
    ¬ Endorelation.Complete (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_complete m east limit (by lines) (by distinct) (by distinct)

theorem ferrers :
    ¬ Endorelation.Ferrers (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_ferrers m east north north east (by lines) (by lines) (by lines) (by lines)

theorem semitransitive :
    ¬ Endorelation.Semitransitive (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_semitransitive m east north east east (by lines) (by lines) (by lines) (by lines)

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_hasIncreasingPair m Lines.npar_irrefl east

theorem has_least :
    ¬ Endorelation.HasLeast (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_hasLeast m fun a => ⟨a, Lines.npar_irrefl a⟩

theorem has_greatest :
    ¬ Endorelation.HasGreatest (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_hasGreatest m fun a => ⟨a, Lines.npar_irrefl a⟩

theorem set_like :
    Endorelation.SetLike (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  (Lines.directed Lines.npar_comm).not_locallyFinite Lines.acutes Lines.acutes_apart Lines.acutes_npar

theorem homogeneous :
    Endorelation.Homogeneous (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Moves.lines fun _ _ _ _ h => by rw [Line.NotParallel, Line.Parallel, h, Line.NotParallel, Line.Parallel]

theorem downward_directed :
    Endorelation.DownwardDirected (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.downwardDirected (Lines.directed (κ := -1) Lines.npar_comm) LineJoins.npar_far

theorem upward_directed :
    Endorelation.UpwardDirected (Odbas.Line.NotParallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  LineJoins.upwardDirected (Lines.directed (κ := -1) Lines.npar_comm) LineJoins.npar_far

end endorelation.plane_hyperbolic_oriented.not_limiting_parallel
