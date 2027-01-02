import Odbas
import Proofs.binary.vector.oplus

/-! (ℝ⁵, ⊕) -/

namespace binary.vector_5.oplus
open Odbas

theorem closed : Binary.Closed ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.oplus.closed 5

theorem unital : Binary.Unital ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.oplus.unital 5

theorem inversible : Binary.Inversible ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.oplus.inversible 5

theorem left_cancellative :
    Binary.LeftCancellative ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.oplus.left_cancellative 5

theorem associative : Binary.Associative ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.oplus.associative 5

theorem commutative : Binary.Commutative ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.oplus.commutative 5

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.oplus.left_absorbant 5

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.oplus.idempotent 5

theorem unipotent : ¬ Binary.Unipotent ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.oplus.unipotent 5

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.oplus.left_zeropotent 5

theorem well_defined : Binary.WellDefined ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.oplus.well_defined 5

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.oplus.left_unar 5

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.oplus.left_autodistributive 5

theorem periodic : ¬ Binary.Periodic ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.oplus.periodic 5

theorem torsion_free : Binary.TorsionFree ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.oplus.torsion_free 5

theorem radicable : Binary.Radicable ((· + ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.oplus.radicable 5

end binary.vector_5.oplus
