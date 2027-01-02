import Odbas
import Proofs.binary.vector.hadamard

/-! (ℝ⁵, ⊙) -/

namespace binary.vector_5.hadamard
open Odbas

theorem closed : Binary.Closed ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.closed 5

theorem unital : Binary.Unital ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.unital 5

theorem left_inversible :
    ¬ Binary.LeftInversible ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.left_inversible 5

theorem right_inversible :
    ¬ Binary.RightInversible ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.right_inversible 5

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.left_cancellative 5

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.right_cancellative 5

theorem associative : Binary.Associative ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.associative 5

theorem commutative : Binary.Commutative ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.commutative 5

theorem absorbant : Binary.Absorbant ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.absorbant 5

theorem idempotent : ¬ Binary.Idempotent ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.idempotent 5

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.unipotent 5

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.left_zeropotent 5

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.right_zeropotent 5

theorem well_defined : Binary.WellDefined ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.well_defined 5

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.left_unar 5

theorem right_unar : ¬ Binary.RightUnar ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.right_unar 5

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.left_autodistributive 5

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.right_autodistributive 5

theorem regular : Binary.Regular ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.regular 5

theorem torsion_free : ¬ Binary.TorsionFree ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.torsion_free 5

theorem radicable : ¬ Binary.Radicable ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.radicable 5

theorem rigid : ¬ Binary.Rigid ((· * ·) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  binary.vector.hadamard.rigid 5

end binary.vector_5.hadamard
