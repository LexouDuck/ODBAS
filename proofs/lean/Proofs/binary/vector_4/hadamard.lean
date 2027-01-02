import Odbas
import Proofs.binary.vector.hadamard

/-! (ℝ⁴, ⊙) -/

namespace binary.vector_4.hadamard
open Odbas

theorem closed : Binary.Closed ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.closed 4

theorem unital : Binary.Unital ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.unital 4

theorem left_inversible :
    ¬ Binary.LeftInversible ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.left_inversible 4

theorem right_inversible :
    ¬ Binary.RightInversible ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.right_inversible 4

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.left_cancellative 4

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.right_cancellative 4

theorem associative : Binary.Associative ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.associative 4

theorem commutative : Binary.Commutative ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.commutative 4

theorem absorbant : Binary.Absorbant ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.absorbant 4

theorem idempotent : ¬ Binary.Idempotent ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.idempotent 4

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.unipotent 4

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.left_zeropotent 4

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.right_zeropotent 4

theorem well_defined : Binary.WellDefined ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.well_defined 4

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.left_unar 4

theorem right_unar : ¬ Binary.RightUnar ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.right_unar 4

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.left_autodistributive 4

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.right_autodistributive 4

theorem regular : Binary.Regular ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.regular 4

theorem torsion_free : ¬ Binary.TorsionFree ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.torsion_free 4

theorem radicable : ¬ Binary.Radicable ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.radicable 4

theorem rigid : ¬ Binary.Rigid ((· * ·) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  binary.vector.hadamard.rigid 4

end binary.vector_4.hadamard
