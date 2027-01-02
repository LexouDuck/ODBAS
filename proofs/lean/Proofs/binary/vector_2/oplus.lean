import Odbas
import Proofs.binary.vector.oplus

/-! (ℝ², ⊕) -/

namespace binary.vector_2.oplus
open Odbas

theorem closed : Binary.Closed ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.oplus.closed 2

theorem unital : Binary.Unital ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.oplus.unital 2

theorem inversible : Binary.Inversible ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.oplus.inversible 2

theorem left_cancellative :
    Binary.LeftCancellative ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.oplus.left_cancellative 2

theorem associative : Binary.Associative ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.oplus.associative 2

theorem commutative : Binary.Commutative ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.oplus.commutative 2

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.oplus.left_absorbant 2

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.oplus.idempotent 2

theorem unipotent : ¬ Binary.Unipotent ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.oplus.unipotent 2

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.oplus.left_zeropotent 2

theorem well_defined : Binary.WellDefined ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.oplus.well_defined 2

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.oplus.left_unar 2

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.oplus.left_autodistributive 2

theorem periodic : ¬ Binary.Periodic ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.oplus.periodic 2

theorem torsion_free : Binary.TorsionFree ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.oplus.torsion_free 2

theorem radicable : Binary.Radicable ((· + ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.oplus.radicable 2

end binary.vector_2.oplus
