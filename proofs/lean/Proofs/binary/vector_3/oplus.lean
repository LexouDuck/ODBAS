import Odbas
import Proofs.binary.vector.oplus

/-! (ℝ³, ⊕) -/

namespace binary.vector_3.oplus
open Odbas

theorem closed : Binary.Closed ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.oplus.closed 3

theorem unital : Binary.Unital ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.oplus.unital 3

theorem inversible : Binary.Inversible ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.oplus.inversible 3

theorem left_cancellative :
    Binary.LeftCancellative ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.oplus.left_cancellative 3

theorem associative : Binary.Associative ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.oplus.associative 3

theorem commutative : Binary.Commutative ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.oplus.commutative 3

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.oplus.left_absorbant 3

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.oplus.idempotent 3

theorem unipotent : ¬ Binary.Unipotent ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.oplus.unipotent 3

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.oplus.left_zeropotent 3

theorem well_defined : Binary.WellDefined ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.oplus.well_defined 3

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.oplus.left_unar 3

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.oplus.left_autodistributive 3

theorem periodic : ¬ Binary.Periodic ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.oplus.periodic 3

theorem torsion_free : Binary.TorsionFree ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.oplus.torsion_free 3

theorem radicable : Binary.Radicable ((· + ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.oplus.radicable 3

end binary.vector_3.oplus
