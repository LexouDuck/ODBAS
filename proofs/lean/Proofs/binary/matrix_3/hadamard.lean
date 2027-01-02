import Odbas
import Proofs.binary.square_matrix.hadamard

/-! (ℝ^{3×3}, ⊙) -/

namespace binary.matrix_3.hadamard
open Odbas

theorem closed :
    Binary.Closed (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.closed 3

theorem unital :
    Binary.Unital (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.unital 3

theorem left_inversible :
    ¬ Binary.LeftInversible (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.left_inversible 3

theorem right_inversible :
    ¬ Binary.RightInversible (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.right_inversible 3

theorem left_cancellative :
    ¬ Binary.LeftCancellative (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.left_cancellative 3

theorem right_cancellative :
    ¬ Binary.RightCancellative (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.right_cancellative 3

theorem associative :
    Binary.Associative (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.associative 3

theorem commutative :
    Binary.Commutative (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.commutative 3

theorem absorbant :
    Binary.Absorbant (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.absorbant 3

theorem idempotent :
    ¬ Binary.Idempotent (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.idempotent 3

theorem unipotent :
    ¬ Binary.Unipotent (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.unipotent 3

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.left_zeropotent 3

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.right_zeropotent 3

theorem well_defined :
    Binary.WellDefined (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.well_defined 3

theorem left_unar :
    ¬ Binary.LeftUnar (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.left_unar 3

theorem right_unar :
    ¬ Binary.RightUnar (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.right_unar 3

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.left_autodistributive 3

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.right_autodistributive 3

theorem regular :
    Binary.Regular (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.regular 3

theorem torsion_free :
    ¬ Binary.TorsionFree (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.torsion_free 3

theorem radicable :
    ¬ Binary.Radicable (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.radicable 3

theorem rigid :
    ¬ Binary.Rigid (Odbas.Matrices.hadamard : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.hadamard.rigid 3

end binary.matrix_3.hadamard
