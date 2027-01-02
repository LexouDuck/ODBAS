import Odbas.Between
import Odbas.LineFacts
import Odbas.Moves

/-! (ℒ⁺(H²), ⦦) -/

namespace endorelation.plane_hyperbolic_oriented.obtuse
open Odbas Odbas.Lines

private noncomputable def m :=
  Lines.directed (κ := -1) Lines.obtuse_comm

theorem anti_reflexive :
    Endorelation.AntiReflexive (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.antiReflexive m Lines.obtuse_irrefl

theorem coreflexive :
    ¬ Endorelation.Coreflexive (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_coreflexive m east back (by lines) (by distinct) (by distinct)

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_antiIdentity m east north (by lines) (by distinct) (by distinct)

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_leftQuasiReflexive m Lines.obtuse_irrefl east back (by lines)

theorem symmetric :
    Endorelation.Symmetric (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.symmetric m

theorem transitive :
    ¬ Endorelation.Transitive (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_transitive m east back east (by lines) (by lines) (by lines)

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_antiTransitive m east back down (by lines) (by lines) (by lines)

theorem cotransitive :
    ¬ Endorelation.Cotransitive (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_cotransitive m east north back (by lines) (by lines) (by lines)

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_transitivityOfIncomparability m east north back (by lines) (by lines) (by lines)

theorem left_total :
    Endorelation.LeftTotal (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.leftTotal m Lines.obtuse_exists

theorem left_unique :
    ¬ Endorelation.LeftUnique (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_leftUnique m east back down (by lines) (by lines) (by distinct) (by distinct)

theorem downward_directed :
    ¬ Endorelation.DownwardDirected (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_downwardDirected m east east.reverse fun x p q => by
    rw [Line.Obtuse, Line.dot_reverse] at q; linarith [p.1, q.1]

theorem dense :
    Endorelation.Dense (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.dense m Lines.obtuse_between

theorem complete :
    ¬ Endorelation.Complete (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_complete m east north (by lines) (by distinct) (by distinct)

theorem ferrers :
    ¬ Endorelation.Ferrers (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_ferrers m east back north falling (by lines) (by lines) (by lines) (by lines)

theorem semitransitive :
    ¬ Endorelation.Semitransitive (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_semitransitive m east back east east (by lines) (by lines) (by lines) (by lines)

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_hasIncreasingPair m Lines.obtuse_irrefl east

theorem has_least :
    ¬ Endorelation.HasLeast (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_hasLeast m fun a => ⟨a, Lines.obtuse_irrefl a⟩

theorem has_greatest :
    ¬ Endorelation.HasGreatest (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Lines.not_hasGreatest m fun a => ⟨a, Lines.obtuse_irrefl a⟩

theorem set_like :
    Endorelation.SetLike (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  (Lines.directed Lines.obtuse_comm).not_locallyFinite Lines.obtuses Lines.obtuses_apart Lines.obtuses_obtuse

theorem homogeneous :
    Endorelation.Homogeneous (Odbas.Line.Obtuse : Odbas.Line (-1) → Odbas.Line (-1) → Prop) :=
  Moves.lines fun _ _ _ _ h => by rw [Line.Obtuse, h, Line.Obtuse]

end endorelation.plane_hyperbolic_oriented.obtuse
