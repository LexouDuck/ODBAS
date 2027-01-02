import Odbas
import Proofs.binary.vector.hadamard

/-! (ℝ², ⊙) -/

namespace binary.vector_2.hadamard
open Odbas

theorem closed : Binary.Closed ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.closed 2

theorem unital : Binary.Unital ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.unital 2

theorem left_inversible :
    ¬ Binary.LeftInversible ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.left_inversible 2

theorem right_inversible :
    ¬ Binary.RightInversible ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.right_inversible 2

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.left_cancellative 2

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.right_cancellative 2

theorem associative : Binary.Associative ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.associative 2

theorem commutative : Binary.Commutative ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.commutative 2

theorem absorbant : Binary.Absorbant ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.absorbant 2

theorem idempotent : ¬ Binary.Idempotent ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.idempotent 2

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.unipotent 2

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.left_zeropotent 2

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.right_zeropotent 2

theorem well_defined : Binary.WellDefined ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.well_defined 2

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.left_unar 2

theorem right_unar : ¬ Binary.RightUnar ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.right_unar 2

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.left_autodistributive 2

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.right_autodistributive 2

theorem regular : Binary.Regular ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.regular 2

theorem torsion_free : ¬ Binary.TorsionFree ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.torsion_free 2

theorem radicable : ¬ Binary.Radicable ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.radicable 2

theorem rigid : ¬ Binary.Rigid ((· * ·) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  binary.vector.hadamard.rigid 2

end binary.vector_2.hadamard
