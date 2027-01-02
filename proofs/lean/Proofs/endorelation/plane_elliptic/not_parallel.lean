import Odbas.Between
import Odbas.LineFacts

/-! (ℒ(ℝP²), ∦) -/

namespace endorelation.plane_elliptic.not_parallel
open Odbas Odbas.Lines

private noncomputable def m :=
  Lines.undirected (κ := 1) Lines.npar_comm Lines.npar_reverse

theorem anti_reflexive :
    Endorelation.AntiReflexive (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.antiReflexive m Lines.npar_irrefl

theorem coreflexive :
    ¬ Endorelation.Coreflexive (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_coreflexive m east north (by lines) (by distinct) (by distinct)

theorem anti_identity :
    Endorelation.AntiIdentity (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  fun a b =>
    ⟨fun h e => Lines.antiReflexive m Lines.npar_irrefl b (e ▸ h), Lines.elliptic_ne a b⟩

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_leftQuasiReflexive m Lines.npar_irrefl east north (by lines)

theorem symmetric :
    Endorelation.Symmetric (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.symmetric m

theorem transitive :
    ¬ Endorelation.Transitive (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_transitive m east north east (by lines) (by lines) (by lines)

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_antiTransitive m east north steep (by lines) (by lines) (by lines)

theorem cotransitive :
    Endorelation.Cotransitive (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.cotransitive m (Lines.npar_cotrans zero_le_one)

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.transitivityOfIncomparability m (Lines.npar_cotrans zero_le_one)

theorem left_total :
    Endorelation.LeftTotal (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.leftTotal m Lines.npar_exists

theorem left_unique :
    ¬ Endorelation.LeftUnique (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_leftUnique m east north steep (by lines) (by lines) (by distinct) (by distinct)

theorem downward_directed :
    Endorelation.DownwardDirected (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.downwardDirected m (Lines.npar_both zero_le_one)

theorem dense :
    Endorelation.Dense (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.dense m Lines.npar_between

theorem complete :
    Endorelation.Complete (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  fun a b h => .inl (Lines.elliptic_ne a b h)

theorem ferrers :
    ¬ Endorelation.Ferrers (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_ferrers m east north north east (by lines) (by lines) (by lines) (by lines)

theorem semitransitive :
    ¬ Endorelation.Semitransitive (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_semitransitive m east north east east (by lines) (by lines) (by lines) (by lines)

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_hasIncreasingPair m Lines.npar_irrefl east

theorem has_least :
    ¬ Endorelation.HasLeast (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_hasLeast m fun a => ⟨a, Lines.npar_irrefl a⟩

theorem has_greatest :
    ¬ Endorelation.HasGreatest (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Lines.not_hasGreatest m fun a => ⟨a, Lines.npar_irrefl a⟩

theorem set_like :
    Endorelation.SetLike (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite (Odbas.Undirected.rel Odbas.Line.NotParallel : Odbas.Undirected 1 → Odbas.Undirected 1 → Prop) :=
  (Lines.undirected Lines.npar_comm Lines.npar_reverse).not_locallyFinite Lines.acutes Lines.acutes_apart Lines.acutes_npar

end endorelation.plane_elliptic.not_parallel
