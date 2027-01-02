import Odbas.Between
import Odbas.LineFacts
import Odbas.LineJoins
import Odbas.Moves

/-! (ℒ(H²), ∦) -/

namespace endorelation.plane_hyperbolic.not_ultraparallel
open Odbas Odbas.Lines

private noncomputable def m :=
  Lines.undirected (κ := -1) Lines.nultra_comm Lines.nultra_reverse

theorem reflexive :
    Endorelation.Reflexive (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.reflexive m Lines.nultra_refl

theorem coreflexive :
    ¬ Endorelation.Coreflexive (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_coreflexive m east north (by lines) (by distinct) (by distinct)

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_antiIdentity m east far (by lines) (by distinct) (by distinct)

theorem symmetric :
    Endorelation.Symmetric (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.symmetric m

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_antiAsymmetric m Lines.nultra_refl east

theorem transitive :
    ¬ Endorelation.Transitive (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_transitive m east north far (by lines) (by lines) (by lines)

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_antiTransitive_of_refl m Lines.nultra_refl east

theorem cotransitive :
    ¬ Endorelation.Cotransitive (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_cotransitive m east far east (by lines) (by lines) (by lines)

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_transitivityOfIncomparability m east far east (by lines) (by lines) (by lines)

theorem left_unique :
    ¬ Endorelation.LeftUnique (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_leftUnique m east east north (by lines) (by lines) (by distinct) (by distinct)

theorem complete :
    ¬ Endorelation.Complete (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_complete m east far (by lines) (by distinct) (by distinct)

theorem ferrers :
    ¬ Endorelation.Ferrers (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_ferrers m east east far far (by lines) (by lines) (by lines) (by lines)

theorem semitransitive :
    ¬ Endorelation.Semitransitive (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_semitransitive m east east east far (by lines) (by lines) (by lines) (by lines)

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_hasIncreasingPair_of m Lines.row Lines.row_ultra

theorem has_least :
    ¬ Endorelation.HasLeast (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_hasLeast m fun a => by
    obtain ⟨x, h⟩ := Lines.ultra_exists a
    exact ⟨x, fun n => n h⟩

theorem has_greatest :
    ¬ Endorelation.HasGreatest (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.not_hasGreatest m fun a => by
    obtain ⟨x, h⟩ := Lines.ultra_exists a
    exact ⟨x, fun n => n h⟩

theorem set_like :
    Endorelation.SetLike (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  (Lines.undirected Lines.nultra_comm Lines.nultra_reverse).not_locallyFinite Lines.acutes Lines.acutes_apart Lines.acutes_nultra

theorem homogeneous :
    Endorelation.Homogeneous (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Moves.undirected fun _ _ _ _ h => by rw [Line.NotUltraparallel, Line.Ultraparallel, h, Line.NotUltraparallel, Line.Ultraparallel]

theorem downward_directed :
    Endorelation.DownwardDirected (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Lines.downwardDirected (Lines.undirected (κ := -1) Lines.nultra_comm Lines.nultra_reverse) (fun a b => (LineJoins.nultra_join a b).imp fun _ h => ⟨Lines.nultra_comm _ _ h.1, Lines.nultra_comm _ _ h.2.1⟩)

theorem upward_directed :
    Endorelation.UpwardDirected (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  LineJoins.upwardDirected (Lines.undirected (κ := -1) Lines.nultra_comm Lines.nultra_reverse) (fun a b => (LineJoins.nultra_join a b).imp fun _ h => ⟨Lines.nultra_comm _ _ h.1, Lines.nultra_comm _ _ h.2.1⟩)

theorem has_joins :
    Endorelation.HasJoins (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  LineJoins.joins (Lines.undirected (κ := -1) Lines.nultra_comm Lines.nultra_reverse) LineJoins.nultra_join

theorem has_meets :
    Endorelation.HasMeets (Odbas.Undirected.rel Odbas.Line.NotUltraparallel : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  (LineJoins.meets_iff (Lines.undirected (κ := -1) Lines.nultra_comm Lines.nultra_reverse)).mpr (LineJoins.joins (Lines.undirected (κ := -1) Lines.nultra_comm Lines.nultra_reverse) LineJoins.nultra_join)

end endorelation.plane_hyperbolic.not_ultraparallel
