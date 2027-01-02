import Odbas
import Proofs.binary.vector.oplus

/-! (ℝ⁴, ⊕) -/

namespace binary.vector_4.oplus
open Odbas

theorem closed : Binary.Closed ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.oplus.closed 4

theorem unital : Binary.Unital ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.oplus.unital 4

theorem inversible : Binary.Inversible ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.oplus.inversible 4

theorem left_cancellative :
    Binary.LeftCancellative ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.oplus.left_cancellative 4

theorem associative : Binary.Associative ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.oplus.associative 4

theorem commutative : Binary.Commutative ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.oplus.commutative 4

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.oplus.left_absorbant 4

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.oplus.idempotent 4

theorem unipotent : ¬ Binary.Unipotent ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.oplus.unipotent 4

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.oplus.left_zeropotent 4

theorem well_defined : Binary.WellDefined ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.oplus.well_defined 4

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.oplus.left_unar 4

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.oplus.left_autodistributive 4

theorem periodic : ¬ Binary.Periodic ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.oplus.periodic 4

theorem torsion_free : Binary.TorsionFree ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.oplus.torsion_free 4

theorem radicable : Binary.Radicable ((· + ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.oplus.radicable 4

end binary.vector_4.oplus
