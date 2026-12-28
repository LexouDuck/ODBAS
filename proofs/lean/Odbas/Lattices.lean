import Mathlib.Order.Lattice
import Mathlib.Order.Max
import Odbas.Binary
import Odbas.Pair

/-! Proofs for the meet ⊓ and the join ⊔ of a lattice without a least nor a greatest element. On
a total order such as ℚ, they are the minimum and the maximum. -/

namespace Odbas.Lattices
set_option linter.unusedSectionVars false
open Binary Pair

section Meet
variable {L : Type*} [Lattice L]

theorem meet_closed : Closed ((· ⊓ ·) : L → L → L) := fun _ _ => ⟨_, rfl⟩
theorem meet_associative : Associative ((· ⊓ ·) : L → L → L) := inf_assoc
theorem meet_commutative : Commutative ((· ⊓ ·) : L → L → L) := inf_comm
theorem meet_idempotent : Idempotent ((· ⊓ ·) : L → L → L) := inf_idem
theorem meet_wellDefined : WellDefined ((· ⊓ ·) : L → L → L) := by
  rintro a b c d rfl rfl; rfl

variable [Nonempty L] [NoMaxOrder L]
theorem meet_not_rightUnital : ¬ RightUnital ((· ⊓ ·) : L → L → L) := fun ⟨e, h, _⟩ =>
  have ⟨a, l⟩ := exists_gt e
  l.not_ge (inf_eq_left.mp (h a))
theorem meet_not_leftCancellative : ¬ LeftCancellative ((· ⊓ ·) : L → L → L) := fun h =>
  have ⟨a⟩ := ‹Nonempty L›
  have ⟨b, l⟩ := exists_gt a
  l.ne (h a a b ((inf_idem a).trans (inf_eq_left.mpr l.le).symm))
theorem meet_not_unipotent : ¬ Unipotent ((· ⊓ ·) : L → L → L) := fun h =>
  have ⟨a⟩ := ‹Nonempty L›
  have ⟨b, l⟩ := exists_gt a
  l.ne ((inf_idem a).symm.trans ((h a b).trans (inf_idem b)))
theorem meet_not_leftZeropotent : ¬ LeftZeropotent ((· ⊓ ·) : L → L → L) := fun h =>
  have ⟨a⟩ := ‹Nonempty L›
  have ⟨b, l⟩ := exists_gt a
  l.not_ge (inf_eq_right.mp (by simpa using h b a))
theorem meet_not_leftUnar : ¬ LeftUnar ((· ⊓ ·) : L → L → L) := fun h =>
  have ⟨a⟩ := ‹Nonempty L›
  have ⟨b, l⟩ := exists_gt a
  l.not_ge (inf_eq_left.mp ((h b a b).trans (inf_idem b)))
theorem meet_not_weaklyInversible : ¬ WeaklyInversible ((· ⊓ ·) : L → L → L) := fun ⟨e, n, _⟩ =>
  have ⟨_, l⟩ := exists_gt e
  l.not_ge (n.elim (fun n => inf_eq_right.mp (n _)) fun n => inf_eq_left.mp (n _))
theorem meet_not_leftAbsorbant [NoMinOrder L] : ¬ LeftAbsorbant ((· ⊓ ·) : L → L → L) :=
  fun ⟨z, h⟩ =>
    have ⟨a, l⟩ := exists_lt z
    l.not_ge (inf_eq_left.mp (h a))

end Meet

section Join
/-! The same for the join: it is the meet of the opposite order. -/
variable {L : Type*} [Lattice L]

theorem join_closed : Closed ((· ⊔ ·) : L → L → L) := fun _ _ => ⟨_, rfl⟩
theorem join_associative : Associative ((· ⊔ ·) : L → L → L) := sup_assoc
theorem join_commutative : Commutative ((· ⊔ ·) : L → L → L) := sup_comm
theorem join_idempotent : Idempotent ((· ⊔ ·) : L → L → L) := sup_idem
theorem join_wellDefined : WellDefined ((· ⊔ ·) : L → L → L) := by
  rintro a b c d rfl rfl; rfl

variable [Nonempty L] [NoMinOrder L]
theorem join_not_rightUnital : ¬ RightUnital ((· ⊔ ·) : L → L → L) :=
  meet_not_rightUnital (L := Lᵒᵈ)
theorem join_not_leftCancellative : ¬ LeftCancellative ((· ⊔ ·) : L → L → L) :=
  meet_not_leftCancellative (L := Lᵒᵈ)
theorem join_not_unipotent : ¬ Unipotent ((· ⊔ ·) : L → L → L) :=
  meet_not_unipotent (L := Lᵒᵈ)
theorem join_not_leftZeropotent : ¬ LeftZeropotent ((· ⊔ ·) : L → L → L) :=
  meet_not_leftZeropotent (L := Lᵒᵈ)
theorem join_not_leftUnar : ¬ LeftUnar ((· ⊔ ·) : L → L → L) :=
  meet_not_leftUnar (L := Lᵒᵈ)
theorem join_not_weaklyInversible : ¬ WeaklyInversible ((· ⊔ ·) : L → L → L) :=
  meet_not_weaklyInversible (L := Lᵒᵈ)
theorem join_not_leftAbsorbant [NoMaxOrder L] : ¬ LeftAbsorbant ((· ⊔ ·) : L → L → L) :=
  meet_not_leftAbsorbant (L := Lᵒᵈ)

end Join

theorem absorptive {L : Type*} [Lattice L] : Absorptive ((· ⊔ ·) : L → L → L) (· ⊓ ·) :=
  fun _ _ => ⟨sup_inf_self, inf_sup_self⟩
theorem distributive {L : Type*} [DistribLattice L] :
    LeftDistributive ((· ⊔ ·) : L → L → L) (· ⊓ ·) := inf_sup_left

theorem meet_conservative {L : Type*} [LinearOrder L] :
    Conservative ((· ⊓ ·) : L → L → L) :=
  fun a b => (le_total a b).imp inf_eq_left.mpr inf_eq_right.mpr
theorem join_conservative {L : Type*} [LinearOrder L] :
    Conservative ((· ⊔ ·) : L → L → L) :=
  fun a b => (le_total b a).imp sup_eq_left.mpr sup_eq_right.mpr

end Odbas.Lattices
