import Odbas.Between
import Odbas.LineFacts
import Odbas.Moves

/-! (ℒ(ℝP²), ∟) -/

namespace endorelation.plane_elliptic.perpendicular
open Odbas Odbas.Lines

private noncomputable def m :=
  Lines.undirected (κ := 1) Lines.perp_comm Lines.perp_reverse

theorem anti_reflexive :
    Endorelation.AntiReflexive (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.antiReflexive m Lines.perp_irrefl

theorem coreflexive :
    ¬ Endorelation.Coreflexive (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_coreflexive m east north (by lines) (by distinct) (by distinct)

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_antiIdentity m east steep (by lines) (by distinct) (by distinct)

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_leftQuasiReflexive m Lines.perp_irrefl east north (by lines)

theorem symmetric :
    Endorelation.Symmetric (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.symmetric m

theorem transitive :
    ¬ Endorelation.Transitive (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_transitive m east north east (by lines) (by lines) (by lines)

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_antiTransitive m east north pole (by lines) (by lines) (by lines)

theorem cotransitive :
    ¬ Endorelation.Cotransitive (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_cotransitive m east steep north (by lines) (by lines) (by lines)

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_transitivityOfIncomparability m east steep north (by lines) (by lines) (by lines)

theorem left_total :
    Endorelation.LeftTotal (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.leftTotal m Lines.perp_exists

theorem left_unique :
    ¬ Endorelation.LeftUnique (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_leftUnique m east north pole (by lines) (by lines) (by distinct) (by distinct)

theorem downward_directed :
    Endorelation.DownwardDirected (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.downwardDirected m Lines.elliptic_perp_both

theorem dense :
    Endorelation.Dense (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.dense m fun a b _ => by
    obtain ⟨x, xa, xb⟩ := Lines.elliptic_perp_both a b
    exact ⟨x, Lines.perp_comm _ _ xa, xb⟩

theorem complete :
    ¬ Endorelation.Complete (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_complete m east steep (by lines) (by distinct) (by distinct)

theorem ferrers :
    ¬ Endorelation.Ferrers (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_ferrers m east north north east (by lines) (by lines) (by lines) (by lines)

theorem semitransitive :
    ¬ Endorelation.Semitransitive (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_semitransitive m east north east east (by lines) (by lines) (by lines) (by lines)

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_hasIncreasingPair m Lines.perp_irrefl east

theorem has_least :
    ¬ Endorelation.HasLeast (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_hasLeast m fun a => ⟨a, Lines.perp_irrefl a⟩

theorem has_greatest :
    ¬ Endorelation.HasGreatest (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_hasGreatest m fun a => ⟨a, Lines.perp_irrefl a⟩

theorem set_like :
    Endorelation.SetLike (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  (Lines.undirected Lines.perp_comm Lines.perp_reverse).not_locallyFinite Lines.through Lines.through_apart Lines.through_perp

theorem homogeneous :
    Endorelation.Homogeneous (Odbas.Undirected.rel Odbas.Line.Perpendicular : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Moves.undirected fun _ _ _ _ h => by rw [Line.Perpendicular, h, Line.Perpendicular]

end endorelation.plane_elliptic.perpendicular
