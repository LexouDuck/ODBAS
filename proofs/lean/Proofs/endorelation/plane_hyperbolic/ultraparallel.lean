import Odbas.Between
import Odbas.LineFacts
import Odbas.LineJoins
import Odbas.Moves

/-! (ℒ(H²), ∥) -/

namespace endorelation.plane_hyperbolic.ultraparallel
open Odbas Odbas.Lines

private noncomputable def m :=
  Lines.undirected (κ := -1) Lines.ultra_comm Lines.ultra_reverse

theorem anti_reflexive :
    Endorelation.AntiReflexive (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.antiReflexive m Lines.ultra_irrefl

theorem coreflexive :
    ¬ Endorelation.Coreflexive (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_coreflexive m east far (by lines) (by distinct) (by distinct)

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_antiIdentity m east north (by lines) (by distinct) (by distinct)

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_leftQuasiReflexive m Lines.ultra_irrefl east far (by lines)

theorem symmetric :
    Endorelation.Symmetric (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.symmetric m

theorem transitive :
    ¬ Endorelation.Transitive (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_transitive m east far east (by lines) (by lines) (by lines)

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_antiTransitive m east far far' (by lines) (by lines) (by lines)

theorem cotransitive :
    ¬ Endorelation.Cotransitive (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_cotransitive m east north far (by lines) (by lines) (by lines)

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_transitivityOfIncomparability m east north far (by lines) (by lines) (by lines)

theorem left_total :
    Endorelation.LeftTotal (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.leftTotal m Lines.ultra_exists

theorem left_unique :
    ¬ Endorelation.LeftUnique (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_leftUnique m east far shallow (by lines) (by lines) (by distinct) (by distinct)

theorem dense :
    Endorelation.Dense (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.dense m Lines.ultra_between

theorem complete :
    ¬ Endorelation.Complete (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_complete m east north (by lines) (by distinct) (by distinct)

theorem ferrers :
    ¬ Endorelation.Ferrers (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_ferrers m east far steep limit (by lines) (by lines) (by lines) (by lines)

theorem semitransitive :
    ¬ Endorelation.Semitransitive (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_semitransitive m east far east east (by lines) (by lines) (by lines) (by lines)

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_hasIncreasingPair m Lines.ultra_irrefl east

theorem has_least :
    ¬ Endorelation.HasLeast (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_hasLeast m fun a => ⟨a, Lines.ultra_irrefl a⟩

theorem has_greatest :
    ¬ Endorelation.HasGreatest (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_hasGreatest m fun a => ⟨a, Lines.ultra_irrefl a⟩

theorem set_like :
    Endorelation.SetLike (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  (Lines.undirected Lines.ultra_comm Lines.ultra_reverse).not_locallyFinite Lines.afar Lines.afar_apart Lines.afar_ultra

theorem homogeneous :
    Endorelation.Homogeneous (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Moves.undirected fun _ _ _ _ h => by rw [Line.Ultraparallel, h, Line.Ultraparallel]

theorem downward_directed :
    Endorelation.DownwardDirected (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.downwardDirected (Lines.undirected (κ := -1) Lines.ultra_comm Lines.ultra_reverse) LineJoins.ultra_both

theorem upward_directed :
    Endorelation.UpwardDirected (Odbas.Undirected.rel Odbas.Line.Ultraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  LineJoins.upwardDirected (Lines.undirected (κ := -1) Lines.ultra_comm Lines.ultra_reverse) LineJoins.ultra_both

end endorelation.plane_hyperbolic.ultraparallel
