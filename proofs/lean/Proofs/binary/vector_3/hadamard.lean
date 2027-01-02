import Odbas
import Proofs.binary.vector.hadamard

/-! (ℝ³, ⊙) -/

namespace binary.vector_3.hadamard
open Odbas

theorem closed : Binary.Closed ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.closed 3

theorem unital : Binary.Unital ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.unital 3

theorem left_inversible :
    ¬ Binary.LeftInversible ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.left_inversible 3

theorem right_inversible :
    ¬ Binary.RightInversible ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.right_inversible 3

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.left_cancellative 3

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.right_cancellative 3

theorem associative : Binary.Associative ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.associative 3

theorem commutative : Binary.Commutative ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.commutative 3

theorem absorbant : Binary.Absorbant ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.absorbant 3

theorem idempotent : ¬ Binary.Idempotent ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.idempotent 3

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.unipotent 3

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.left_zeropotent 3

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.right_zeropotent 3

theorem well_defined : Binary.WellDefined ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.well_defined 3

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.left_unar 3

theorem right_unar : ¬ Binary.RightUnar ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.right_unar 3

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.left_autodistributive 3

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.right_autodistributive 3

theorem regular : Binary.Regular ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.regular 3

theorem torsion_free : ¬ Binary.TorsionFree ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.torsion_free 3

theorem radicable : ¬ Binary.Radicable ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.radicable 3

theorem rigid : ¬ Binary.Rigid ((· * ·) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  binary.vector.hadamard.rigid 3

end binary.vector_3.hadamard
