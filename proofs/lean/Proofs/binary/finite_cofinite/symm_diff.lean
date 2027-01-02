import Odbas
import Odbas.FiniteCofinite
import Odbas.FiniteCofiniteFacts
import Odbas.Terms
import Proofs.binary.bool.xor

/-! (FC(ℕ), ▵) -/

namespace binary.finite_cofinite.symm_diff
open Odbas

theorem well_defined :
    Binary.WellDefined (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Halves.wellDefined Ends.halves

theorem closed :
    Binary.Closed (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Halves.closed Ends.halves

theorem unital :
    Binary.Unital (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Halves.unital Ends.halves

theorem inversible :
    Binary.Inversible (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Halves.inversible Ends.halves

theorem associative :
    Binary.Associative (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem flexible :
    Binary.Flexible (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem left_involutory :
    Binary.LeftInvolutory (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem semisymmetric :
    Binary.Semisymmetric (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem commutative :
    Binary.Commutative (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem centerless :
    ¬ Binary.Centerless (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Halves.not_centerless Ends.halves (FiniteCofinite.single_ne_bot 0)

theorem anticommutative :
    Binary.Anticommutative (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Halves.anticommutative Ends.halves

theorem left_anticommutative :
    Binary.LeftAnticommutative (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Halves.leftAnticommutative Ends.halves

theorem right_anticommutative :
    Binary.RightAnticommutative (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Halves.rightAnticommutative Ends.halves

theorem idempotent :
    ¬ Binary.Idempotent (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Halves.not_idempotent Ends.halves (FiniteCofinite.single_ne_bot 0)

theorem conservative :
    ¬ Binary.Conservative (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Halves.not_conservative Ends.halves (FiniteCofinite.single_ne_bot 0)

theorem unipotent :
    Binary.Unipotent (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Halves.unipotent Ends.halves

theorem periodic :
    Binary.Periodic (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Halves.periodic Ends.halves

theorem torsion_free :
    ¬ Binary.TorsionFree (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Halves.not_torsionFree Ends.halves (FiniteCofinite.single_ne_bot 0)

theorem radicable :
    ¬ Binary.Radicable (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Halves.not_radicable Ends.halves (FiniteCofinite.single_ne_bot 0)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.leftZeropotent (Ends.symmDiff FiniteCofinite.ne) binary.bool.xor.left_zeropotent

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.rightZeropotent (Ends.symmDiff FiniteCofinite.ne) binary.bool.xor.right_zeropotent

theorem left_unar :
    ¬ Binary.LeftUnar (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.leftUnar (Ends.symmDiff FiniteCofinite.ne) binary.bool.xor.left_unar

theorem right_unar :
    ¬ Binary.RightUnar (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.rightUnar (Ends.symmDiff FiniteCofinite.ne) binary.bool.xor.right_unar

theorem left_zero :
    ¬ Binary.LeftZero (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.leftZero (Ends.symmDiff FiniteCofinite.ne) binary.bool.xor.left_zero

theorem right_zero :
    ¬ Binary.RightZero (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.rightZero (Ends.symmDiff FiniteCofinite.ne) binary.bool.xor.right_zero

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.leftAutodistributive (Ends.symmDiff FiniteCofinite.ne) binary.bool.xor.left_autodistributive

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.rightAutodistributive (Ends.symmDiff FiniteCofinite.ne) binary.bool.xor.right_autodistributive

theorem diassociative :
    Binary.Diassociative (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem moufang :
    Binary.Moufang (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem left_alternative :
    Binary.LeftAlternative (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem right_alternative :
    Binary.RightAlternative (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem left_semimedial :
    Binary.LeftSemimedial (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem right_semimedial :
    Binary.RightSemimedial (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem medial :
    Binary.Medial (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Halves.medial Ends.halves

theorem jordan_identity :
    Binary.JordanIdentity (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  by each_number

theorem central :
    ¬ Binary.Central (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Part.central (Ends.symmDiff FiniteCofinite.ne) binary.bool.xor.central

theorem functionally_complete :
    ¬ Binary.FunctionallyComplete (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Terms.not_complete_of (z := ⊥) (b := ⊤) (by simp) FiniteCofinite.ne'

theorem rigid :
    ¬ Binary.Rigid (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Symmetries.not_rigid FiniteCofinite.moved FiniteCofinite.moved_moved (fun a b => FiniteCofinite.ext fun x => by first | exact Iff.rfl | (simp only [FiniteCofinite.mem_diff, FiniteCofinite.mem_symmDiff]; exact Iff.rfl)) FiniteCofinite.moved_single

theorem solvable :
    Binary.Solvable (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Halves.solvable Ends.halves

theorem simple :
    ¬ Binary.Simple (symmDiff : Odbas.FiniteCofinite → Odbas.FiniteCofinite → Odbas.FiniteCofinite) :=
  Halves.not_simple Ends.halves (FiniteCofinite.single_ne_bot 0) (FiniteCofinite.single_ne_bot 1) fun h => FiniteCofinite.one_zero h.le

end binary.finite_cofinite.symm_diff
