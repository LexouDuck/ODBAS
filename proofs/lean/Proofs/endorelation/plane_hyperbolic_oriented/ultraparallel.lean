import Odbas.Between
import Odbas.LineFacts
import Odbas.LineJoins
import Odbas.Moves

/-! (ℒ⁺(H²), ∥) -/

namespace endorelation.plane_hyperbolic_oriented.ultraparallel
open Odbas Odbas.Lines

private noncomputable def m :=
  Lines.directed (κ := -1) Lines.ultra_comm

theorem anti_reflexive :
    Endorelation.AntiReflexive (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.antiReflexive m Lines.ultra_irrefl

theorem coreflexive :
    ¬ Endorelation.Coreflexive (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_coreflexive m east far (by lines) (by distinct) (by distinct)

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_antiIdentity m east north (by lines) (by distinct) (by distinct)

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_leftQuasiReflexive m Lines.ultra_irrefl east far (by lines)

theorem symmetric :
    Endorelation.Symmetric (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.symmetric m

theorem transitive :
    ¬ Endorelation.Transitive (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_transitive m east far east (by lines) (by lines) (by lines)

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_antiTransitive m east far far' (by lines) (by lines) (by lines)

theorem cotransitive :
    ¬ Endorelation.Cotransitive (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_cotransitive m east north far (by lines) (by lines) (by lines)

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_transitivityOfIncomparability m east north far (by lines) (by lines) (by lines)

theorem left_total :
    Endorelation.LeftTotal (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.leftTotal m Lines.ultra_exists

theorem left_unique :
    ¬ Endorelation.LeftUnique (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_leftUnique m east far shallow (by lines) (by lines) (by distinct) (by distinct)

theorem dense :
    Endorelation.Dense (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.dense m Lines.ultra_between

theorem complete :
    ¬ Endorelation.Complete (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_complete m east north (by lines) (by distinct) (by distinct)

theorem ferrers :
    ¬ Endorelation.Ferrers (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_ferrers m east far steep limit (by lines) (by lines) (by lines) (by lines)

theorem semitransitive :
    ¬ Endorelation.Semitransitive (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_semitransitive m east far east east (by lines) (by lines) (by lines) (by lines)

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_hasIncreasingPair m Lines.ultra_irrefl east

theorem has_least :
    ¬ Endorelation.HasLeast (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_hasLeast m fun a => ⟨a, Lines.ultra_irrefl a⟩

theorem has_greatest :
    ¬ Endorelation.HasGreatest (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_hasGreatest m fun a => ⟨a, Lines.ultra_irrefl a⟩

theorem set_like :
    Endorelation.SetLike (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  (Lines.directed Lines.ultra_comm).not_locallyFinite Lines.afar Lines.afar_apart Lines.afar_ultra

theorem homogeneous :
    Endorelation.Homogeneous (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Moves.lines fun _ _ _ _ h => by rw [Line.Ultraparallel, h, Line.Ultraparallel]

theorem downward_directed :
    Endorelation.DownwardDirected (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.downwardDirected (Lines.directed (κ := -1) Lines.ultra_comm) LineJoins.ultra_both

theorem upward_directed :
    Endorelation.UpwardDirected (Odbas.Line.Ultraparallel : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  LineJoins.upwardDirected (Lines.directed (κ := -1) Lines.ultra_comm) LineJoins.ultra_both

end endorelation.plane_hyperbolic_oriented.ultraparallel
