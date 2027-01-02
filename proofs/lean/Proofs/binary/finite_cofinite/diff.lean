import Odbas
import Odbas.FiniteCofinite
import Odbas.FiniteCofiniteFacts
import Odbas.Terms
import Proofs.binary.bool.nimp

/-! (FC(ℕ), ∖) -/

namespace binary.finite_cofinite.diff
open Odbas

theorem weakly_inversible :
    Binary.WeaklyInversible ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  ⟨⊥, .inr fun a => sdiff_bot, fun a => ⟨a, sdiff_self, sdiff_self⟩⟩

theorem regular :
    ¬ Binary.Regular ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun h => by
  obtain ⟨x, e⟩ := h ⊤
  exact FiniteCofinite.ne (by simpa using e)

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.leftCancellative (Ends.diff FiniteCofinite.ne) binary.bool.nimp.left_cancellative

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.rightCancellative (Ends.diff FiniteCofinite.ne) binary.bool.nimp.right_cancellative

theorem associative :
    ¬ Binary.Associative ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.associative (Ends.diff FiniteCofinite.ne) binary.bool.nimp.associative

theorem flexible :
    ¬ Binary.Flexible ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.flexible (Ends.diff FiniteCofinite.ne) binary.bool.nimp.flexible

theorem commutative :
    ¬ Binary.Commutative ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.commutative (Ends.diff FiniteCofinite.ne) binary.bool.nimp.commutative

theorem left_absorbant :
    Binary.LeftAbsorbant ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  ⟨⊥, fun a => bot_sdiff⟩

theorem idempotent :
    ¬ Binary.Idempotent ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.idempotent (Ends.diff FiniteCofinite.ne) binary.bool.nimp.idempotent

theorem conservative :
    ¬ Binary.Conservative ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.conservative (Ends.diff FiniteCofinite.ne) binary.bool.nimp.conservative

theorem unipotent :
    Binary.Unipotent ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.leftZeropotent (Ends.diff FiniteCofinite.ne) binary.bool.nimp.left_zeropotent

theorem right_zeropotent :
    Binary.RightZeropotent ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem left_unar :
    ¬ Binary.LeftUnar ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.leftUnar (Ends.diff FiniteCofinite.ne) binary.bool.nimp.left_unar

theorem right_unar :
    ¬ Binary.RightUnar ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.rightUnar (Ends.diff FiniteCofinite.ne) binary.bool.nimp.right_unar

theorem left_zero :
    ¬ Binary.LeftZero ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.leftZero (Ends.diff FiniteCofinite.ne) binary.bool.nimp.left_zero

theorem right_zero :
    ¬ Binary.RightZero ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.rightZero (Ends.diff FiniteCofinite.ne) binary.bool.nimp.right_zero

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.leftAutodistributive (Ends.diff FiniteCofinite.ne) binary.bool.nimp.left_autodistributive

theorem right_autodistributive :
    Binary.RightAutodistributive ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem power_associative :
    ¬ Binary.PowerAssociative ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.powerAssociative (Ends.diff FiniteCofinite.ne) binary.bool.nimp.power_associative

theorem moufang :
    ¬ Binary.Moufang ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.moufang (Ends.diff FiniteCofinite.ne) binary.bool.nimp.moufang

theorem left_alternative :
    ¬ Binary.LeftAlternative ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.leftAlternative (Ends.diff FiniteCofinite.ne) binary.bool.nimp.left_alternative

theorem right_alternative :
    ¬ Binary.RightAlternative ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.rightAlternative (Ends.diff FiniteCofinite.ne) binary.bool.nimp.right_alternative

theorem left_semimedial :
    ¬ Binary.LeftSemimedial ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.leftSemimedial (Ends.diff FiniteCofinite.ne) binary.bool.nimp.left_semimedial

theorem right_semimedial :
    ¬ Binary.RightSemimedial ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.rightSemimedial (Ends.diff FiniteCofinite.ne) binary.bool.nimp.right_semimedial

theorem medial :
    ¬ Binary.Medial ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.medial (Ends.diff FiniteCofinite.ne) binary.bool.nimp.medial

theorem jordan_identity :
    Binary.JordanIdentity ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem central :
    ¬ Binary.Central ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.central (Ends.diff FiniteCofinite.ne) binary.bool.nimp.central

theorem functionally_complete :
    ¬ Binary.FunctionallyComplete ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Terms.not_complete_of (z := ⊥) (b := ⊤) (by simp) FiniteCofinite.ne'

theorem rigid :
    ¬ Binary.Rigid ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Symmetries.not_rigid FiniteCofinite.moved FiniteCofinite.moved_moved (fun a b => FiniteCofinite.ext fun x => by first | exact Iff.rfl | (simp only [FiniteCofinite.mem_diff, FiniteCofinite.mem_symmDiff]; exact Iff.rfl)) FiniteCofinite.moved_single

theorem well_defined :
    Binary.WellDefined ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by rintro a b c d rfl rfl; rfl

theorem closed :
    Binary.Closed ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun _ _ => ⟨_, rfl⟩

theorem right_unital :
    Binary.RightUnital ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  ⟨⊥, fun a => sdiff_bot, fun g h => (sdiff_self.symm.trans (h g)).symm⟩

theorem radicable :
    ¬ Binary.Radicable ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun h => by obtain ⟨x, e⟩ := h ⊤ 1; exact FiniteCofinite.ne (sdiff_self.symm.trans e)

theorem right_absorbant :
    ¬ Binary.RightAbsorbant ((· \ ·) : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  fun ⟨z, h⟩ => by
  obtain rfl : ⊥ = z := sdiff_self.symm.trans (h z)
  exact FiniteCofinite.ne' (sdiff_bot.symm.trans (h ⊤))

end binary.finite_cofinite.diff
