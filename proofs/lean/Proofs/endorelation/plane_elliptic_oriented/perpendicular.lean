import Odbas.Between
import Odbas.LineFacts
import Odbas.Moves

/-! (ℒ⁺(ℝP²), ∟) -/

namespace endorelation.plane_elliptic_oriented.perpendicular
open Odbas Odbas.Lines

private noncomputable def m :=
  Lines.directed (κ := 1) Lines.perp_comm

theorem anti_reflexive :
    Endorelation.AntiReflexive (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.antiReflexive m Lines.perp_irrefl

theorem coreflexive :
    ¬ Endorelation.Coreflexive (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.not_coreflexive m east north (by lines) (by distinct) (by distinct)

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.not_antiIdentity m east steep (by lines) (by distinct) (by distinct)

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.not_leftQuasiReflexive m Lines.perp_irrefl east north (by lines)

theorem symmetric :
    Endorelation.Symmetric (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.symmetric m

theorem transitive :
    ¬ Endorelation.Transitive (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.not_transitive m east north east (by lines) (by lines) (by lines)

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.not_antiTransitive m east north pole (by lines) (by lines) (by lines)

theorem cotransitive :
    ¬ Endorelation.Cotransitive (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.not_cotransitive m east steep north (by lines) (by lines) (by lines)

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.not_transitivityOfIncomparability m east steep north (by lines) (by lines) (by lines)

theorem left_total :
    Endorelation.LeftTotal (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.leftTotal m Lines.perp_exists

theorem left_unique :
    ¬ Endorelation.LeftUnique (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.not_leftUnique m east north pole (by lines) (by lines) (by distinct) (by distinct)

theorem downward_directed :
    Endorelation.DownwardDirected (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.downwardDirected m Lines.elliptic_perp_both

theorem dense :
    Endorelation.Dense (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.dense m fun a b _ => by
    obtain ⟨x, xa, xb⟩ := Lines.elliptic_perp_both a b
    exact ⟨x, Lines.perp_comm _ _ xa, xb⟩

theorem complete :
    ¬ Endorelation.Complete (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.not_complete m east steep (by lines) (by distinct) (by distinct)

theorem ferrers :
    ¬ Endorelation.Ferrers (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.not_ferrers m east north north east (by lines) (by lines) (by lines) (by lines)

theorem semitransitive :
    ¬ Endorelation.Semitransitive (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.not_semitransitive m east north east east (by lines) (by lines) (by lines) (by lines)

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.not_hasIncreasingPair m Lines.perp_irrefl east

theorem has_least :
    ¬ Endorelation.HasLeast (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.not_hasLeast m fun a => ⟨a, Lines.perp_irrefl a⟩

theorem has_greatest :
    ¬ Endorelation.HasGreatest (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Lines.not_hasGreatest m fun a => ⟨a, Lines.perp_irrefl a⟩

theorem set_like :
    Endorelation.SetLike (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  (Lines.directed Lines.perp_comm).not_locallyFinite Lines.through Lines.through_apart Lines.through_perp

theorem homogeneous :
    Endorelation.Homogeneous (Odbas.Line.Perpendicular : Odbas.Line 1 → Odbas.Line 1 → Prop) :=
  Moves.lines fun _ _ _ _ h => by rw [Line.Perpendicular, h, Line.Perpendicular]

end endorelation.plane_elliptic_oriented.perpendicular
