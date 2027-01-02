import Odbas.Between
import Odbas.Complete
import Odbas.LineFacts
import Odbas.LineJoins
import Odbas.Moves

/-! (ℒ(H²), ⫴) -/

namespace endorelation.plane_hyperbolic.limiting_parallel
open Odbas Odbas.Lines

private noncomputable def m :=
  Lines.undirected (κ := -1) Lines.par_comm Lines.par_reverse

theorem reflexive :
    Endorelation.Reflexive (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.reflexive m Lines.par_refl

theorem coreflexive :
    ¬ Endorelation.Coreflexive (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_coreflexive m east limit (by lines) (by distinct) (by distinct)

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_antiIdentity m east north (by lines) (by distinct) (by distinct)

theorem symmetric :
    Endorelation.Symmetric (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.symmetric m

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_antiAsymmetric m Lines.par_refl east

theorem transitive :
    ¬ Endorelation.Transitive (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_transitive m east limit north (by lines) (by lines) (by lines)

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_antiTransitive_of_refl m Lines.par_refl east

theorem cotransitive :
    ¬ Endorelation.Cotransitive (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_cotransitive m east north east (by lines) (by lines) (by lines)

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_transitivityOfIncomparability m east north east (by lines) (by lines) (by lines)

theorem left_unique :
    ¬ Endorelation.LeftUnique (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_leftUnique m east east limit (by lines) (by lines) (by distinct) (by distinct)

theorem complete :
    ¬ Endorelation.Complete (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_complete m east north (by lines) (by distinct) (by distinct)

theorem ferrers :
    ¬ Endorelation.Ferrers (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_ferrers m east east north north (by lines) (by lines) (by lines) (by lines)

theorem semitransitive :
    ¬ Endorelation.Semitransitive (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_semitransitive m east east east north (by lines) (by lines) (by lines) (by lines)

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_hasIncreasingPair_of m Lines.fan Lines.fan_npar

theorem has_least :
    ¬ Endorelation.HasLeast (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_hasLeast m Lines.npar_exists

theorem has_greatest :
    ¬ Endorelation.HasGreatest (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_hasGreatest m Lines.npar_exists

theorem set_like :
    Endorelation.SetLike (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  (Lines.undirected Lines.par_comm Lines.par_reverse).not_locallyFinite Lines.limits Lines.limits_apart Lines.limits_par

theorem homogeneous :
    Endorelation.Homogeneous (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Moves.undirected fun _ _ _ _ h => by rw [Line.Parallel, h, Line.Parallel]

theorem dedekind_complete :
    ¬ Endorelation.DedekindComplete (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Complete.not_limiting_parallel (Lines.undirected Lines.par_comm Lines.par_reverse)

theorem downward_directed :
    Endorelation.DownwardDirected (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.downwardDirected (Lines.undirected (κ := -1) Lines.par_comm Lines.par_reverse) LineJoins.parallel_both

theorem upward_directed :
    Endorelation.UpwardDirected (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  LineJoins.upwardDirected (Lines.undirected (κ := -1) Lines.par_comm Lines.par_reverse) LineJoins.parallel_both

theorem has_joins :
    ¬ Endorelation.HasJoins (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  LineJoins.not_joins (Lines.undirected (κ := -1) Lines.par_comm Lines.par_reverse) Lines.east Lines.north LineJoins.par_no_join

theorem has_meets :
    ¬ Endorelation.HasMeets (Odbas.Undirected.rel Odbas.Line.Parallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  fun h => LineJoins.not_joins (Lines.undirected (κ := -1) Lines.par_comm Lines.par_reverse) Lines.east Lines.north LineJoins.par_no_join ((LineJoins.meets_iff (Lines.undirected (κ := -1) Lines.par_comm Lines.par_reverse)).mp h)

end endorelation.plane_hyperbolic.limiting_parallel
