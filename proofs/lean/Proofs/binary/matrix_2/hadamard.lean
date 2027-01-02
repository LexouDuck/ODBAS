import Odbas
import Proofs.binary.square_matrix.hadamard

/-! (ℝ^{2×2}, ⊙) -/

namespace binary.matrix_2.hadamard
open Odbas

theorem closed :
    Binary.Closed (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.closed 2

theorem unital :
    Binary.Unital (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.unital 2

theorem left_inversible :
    ¬ Binary.LeftInversible (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.left_inversible 2

theorem right_inversible :
    ¬ Binary.RightInversible (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.right_inversible 2

theorem left_cancellative :
    ¬ Binary.LeftCancellative (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.left_cancellative 2

theorem right_cancellative :
    ¬ Binary.RightCancellative (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.right_cancellative 2

theorem associative :
    Binary.Associative (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.associative 2

theorem commutative :
    Binary.Commutative (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.commutative 2

theorem absorbant :
    Binary.Absorbant (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.absorbant 2

theorem idempotent :
    ¬ Binary.Idempotent (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.idempotent 2

theorem unipotent :
    ¬ Binary.Unipotent (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.unipotent 2

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.left_zeropotent 2

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.right_zeropotent 2

theorem well_defined :
    Binary.WellDefined (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.well_defined 2

theorem left_unar :
    ¬ Binary.LeftUnar (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.left_unar 2

theorem right_unar :
    ¬ Binary.RightUnar (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.right_unar 2

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.left_autodistributive 2

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.right_autodistributive 2

theorem regular :
    Binary.Regular (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.regular 2

theorem torsion_free :
    ¬ Binary.TorsionFree (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.torsion_free 2

theorem radicable :
    ¬ Binary.Radicable (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.radicable 2

theorem rigid :
    ¬ Binary.Rigid (Odbas.Matrices.hadamard : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.hadamard.rigid 2

end binary.matrix_2.hadamard
