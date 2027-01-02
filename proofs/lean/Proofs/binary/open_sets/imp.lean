import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sets.Opens
import Odbas
import Odbas.OpenSets
import Odbas.Terms
import Proofs.binary.bool.imp

/-! (𝒪(ℝ), ⇒) -/

namespace binary.open_sets.imp
open Odbas

theorem well_defined :
    Binary.WellDefined ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  by rintro a b c d rfl rfl; rfl

theorem closed :
    Binary.Closed ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  by (repeat intro); simp [himp_himp, inf_comm, inf_left_comm, himp_inf_distrib]

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.leftCancellative (Ends.imp OpenSets.ne) binary.bool.imp.left_cancellative

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.rightCancellative (Ends.imp OpenSets.ne) binary.bool.imp.right_cancellative

theorem associative :
    ¬ Binary.Associative ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.associative (Ends.imp OpenSets.ne) binary.bool.imp.associative

theorem flexible :
    ¬ Binary.Flexible ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.flexible (Ends.imp OpenSets.ne) binary.bool.imp.flexible

theorem commutative :
    ¬ Binary.Commutative ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.commutative (Ends.imp OpenSets.ne) binary.bool.imp.commutative

theorem right_absorbant :
    Binary.RightAbsorbant ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  ⟨⊤, fun _ => himp_top⟩

theorem idempotent :
    ¬ Binary.Idempotent ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.idempotent (Ends.imp OpenSets.ne) binary.bool.imp.idempotent

theorem conservative :
    ¬ Binary.Conservative ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.conservative (Ends.imp OpenSets.ne) binary.bool.imp.conservative

theorem unipotent :
    Binary.Unipotent ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  by (repeat intro); simp [himp_himp, inf_comm, inf_left_comm, himp_inf_distrib]

theorem radicable :
    ¬ Binary.Radicable ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun h => by obtain ⟨x, e⟩ := h ⊥ 1; exact OpenSets.ne' (himp_self.symm.trans e)

theorem left_zeropotent :
    Binary.LeftZeropotent ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  by (repeat intro); simp [himp_himp, inf_comm, inf_left_comm, himp_inf_distrib]

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.rightZeropotent (Ends.imp OpenSets.ne) binary.bool.imp.right_zeropotent

theorem left_unar :
    ¬ Binary.LeftUnar ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.leftUnar (Ends.imp OpenSets.ne) binary.bool.imp.left_unar

theorem right_unar :
    ¬ Binary.RightUnar ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.rightUnar (Ends.imp OpenSets.ne) binary.bool.imp.right_unar

theorem left_zero :
    ¬ Binary.LeftZero ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.leftZero (Ends.imp OpenSets.ne) binary.bool.imp.left_zero

theorem right_zero :
    ¬ Binary.RightZero ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.rightZero (Ends.imp OpenSets.ne) binary.bool.imp.right_zero

theorem left_autodistributive :
    Binary.LeftAutodistributive ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  by (repeat intro); simp [himp_himp, inf_comm, inf_left_comm, himp_inf_distrib]

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.rightAutodistributive (Ends.imp OpenSets.ne) binary.bool.imp.right_autodistributive

theorem power_associative :
    ¬ Binary.PowerAssociative ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.powerAssociative (Ends.imp OpenSets.ne) binary.bool.imp.power_associative

theorem moufang :
    ¬ Binary.Moufang ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.moufang (Ends.imp OpenSets.ne) binary.bool.imp.moufang

theorem left_alternative :
    ¬ Binary.LeftAlternative ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.leftAlternative (Ends.imp OpenSets.ne) binary.bool.imp.left_alternative

theorem right_alternative :
    ¬ Binary.RightAlternative ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.rightAlternative (Ends.imp OpenSets.ne) binary.bool.imp.right_alternative

theorem left_semimedial :
    ¬ Binary.LeftSemimedial ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.leftSemimedial (Ends.imp OpenSets.ne) binary.bool.imp.left_semimedial

theorem right_semimedial :
    ¬ Binary.RightSemimedial ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.rightSemimedial (Ends.imp OpenSets.ne) binary.bool.imp.right_semimedial

theorem medial :
    ¬ Binary.Medial ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.medial (Ends.imp OpenSets.ne) binary.bool.imp.medial

theorem jordan_identity :
    Binary.JordanIdentity ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  by (repeat intro); simp [himp_himp, inf_comm, inf_left_comm, himp_inf_distrib]

theorem central :
    ¬ Binary.Central ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Part.central (Ends.imp OpenSets.ne) binary.bool.imp.central

theorem functionally_complete :
    ¬ Binary.FunctionallyComplete ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Terms.not_complete_of (z := ⊤) (b := ⊥) himp_self OpenSets.ne

theorem rigid :
    ¬ Binary.Rigid ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  Symmetries.not_rigid OpenSets.turned OpenSets.turned_turned OpenSets.turned_imp OpenSets.turned_left

theorem left_unital :
    Binary.LeftUnital ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  ⟨⊤, fun _ => top_himp, fun g h => (himp_self.symm.trans (h g)).symm⟩

theorem weakly_inversible :
    Binary.WeaklyInversible ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  ⟨⊤, .inl fun _ => top_himp, fun a => ⟨a, himp_self, himp_self⟩⟩

theorem regular :
    Binary.Regular ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun a => ⟨a, by show (a ⇨ a) ⇨ a = a; rw [himp_self, top_himp]⟩

theorem uniquely_regular :
    ¬ Binary.UniquelyRegular ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun h => by
  obtain ⟨x, _, u⟩ := h ⊤
  have all (y : OpenSets.Open) : y = x := u y ⟨himp_top, by show (y ⇨ ⊤) ⇨ y = y; rw [himp_top, top_himp]⟩
  exact OpenSets.ne ((all ⊥).trans (all ⊤).symm)

theorem absorbant :
    ¬ Binary.Absorbant ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun ⟨z, h⟩ => by
  obtain rfl : ⊤ = z := himp_self.symm.trans (h z).1
  exact OpenSets.ne (top_himp.symm.trans (h ⊥).2)

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· ⇨ ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ) :=
  fun ⟨z, h⟩ => by
  obtain rfl : ⊤ = z := himp_self.symm.trans (h z)
  exact OpenSets.ne (top_himp.symm.trans (h ⊥))

end binary.open_sets.imp
