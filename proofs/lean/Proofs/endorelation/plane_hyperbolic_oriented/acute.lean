import Odbas.Between
import Odbas.LineFacts
import Odbas.Moves

/-! (ℒ⁺(H²), ⦟) -/

namespace endorelation.plane_hyperbolic_oriented.acute
open Odbas Odbas.Lines

private noncomputable def m :=
  Lines.directed (κ := -1) Lines.acute_comm

theorem anti_reflexive :
    Endorelation.AntiReflexive (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.antiReflexive m Lines.acute_irrefl

theorem coreflexive :
    ¬ Endorelation.Coreflexive (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_coreflexive m east steep (by lines) (by distinct) (by distinct)

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_antiIdentity m east north (by lines) (by distinct) (by distinct)

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_leftQuasiReflexive m Lines.acute_irrefl east steep (by lines)

theorem symmetric :
    Endorelation.Symmetric (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.symmetric m

theorem transitive :
    ¬ Endorelation.Transitive (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_transitive m east steep east (by lines) (by lines) (by lines)

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_antiTransitive m east steep shallow (by lines) (by lines) (by lines)

theorem cotransitive :
    ¬ Endorelation.Cotransitive (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_cotransitive m east north falling (by lines) (by lines) (by lines)

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_transitivityOfIncomparability m east north falling (by lines) (by lines) (by lines)

theorem left_total :
    Endorelation.LeftTotal (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.leftTotal m Lines.acute_exists

theorem left_unique :
    ¬ Endorelation.LeftUnique (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_leftUnique m east steep north (by lines) (by lines) (by distinct) (by distinct)

theorem downward_directed :
    ¬ Endorelation.DownwardDirected (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_downwardDirected m east east.reverse fun x p q => by
    rw [Line.Acute, Line.dot_reverse] at q; linarith [p.1, q.1]

theorem dense :
    Endorelation.Dense (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.dense m Lines.acute_between

theorem complete :
    ¬ Endorelation.Complete (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_complete m east north (by lines) (by distinct) (by distinct)

theorem ferrers :
    ¬ Endorelation.Ferrers (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_ferrers m east steep steep east (by lines) (by lines) (by lines) (by lines)

theorem semitransitive :
    ¬ Endorelation.Semitransitive (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_semitransitive m east steep east east (by lines) (by lines) (by lines) (by lines)

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_hasIncreasingPair m Lines.acute_irrefl east

theorem has_least :
    ¬ Endorelation.HasLeast (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_hasLeast m fun a => ⟨a, Lines.acute_irrefl a⟩

theorem has_greatest :
    ¬ Endorelation.HasGreatest (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_hasGreatest m fun a => ⟨a, Lines.acute_irrefl a⟩

theorem set_like :
    Endorelation.SetLike (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  (Lines.directed Lines.acute_comm).not_locallyFinite Lines.acutes Lines.acutes_apart Lines.acutes_acute

theorem homogeneous :
    Endorelation.Homogeneous (Odbas.Line.Acute : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Moves.lines fun _ _ _ _ h => by rw [Line.Acute, h, Line.Acute]

end endorelation.plane_hyperbolic_oriented.acute
