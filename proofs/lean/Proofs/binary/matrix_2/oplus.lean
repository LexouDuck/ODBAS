import Odbas
import Proofs.binary.square_matrix.oplus

/-! (ℝ^{2×2}, ⊕) -/

namespace binary.matrix_2.oplus
open Odbas

theorem closed :
    Binary.Closed ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.oplus.closed 2

theorem unital :
    Binary.Unital ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.oplus.unital 2

theorem inversible :
    Binary.Inversible ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.oplus.inversible 2

theorem left_cancellative :
    Binary.LeftCancellative ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.oplus.left_cancellative 2

theorem associative :
    Binary.Associative ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.oplus.associative 2

theorem commutative :
    Binary.Commutative ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.oplus.commutative 2

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.oplus.left_absorbant 2

theorem idempotent :
    ¬ Binary.Idempotent ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.oplus.idempotent 2

theorem unipotent :
    ¬ Binary.Unipotent ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.oplus.unipotent 2

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.oplus.left_zeropotent 2

theorem well_defined :
    Binary.WellDefined ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.oplus.well_defined 2

theorem left_unar :
    ¬ Binary.LeftUnar ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.oplus.left_unar 2

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.oplus.left_autodistributive 2

theorem periodic :
    ¬ Binary.Periodic ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.oplus.periodic 2

theorem torsion_free :
    Binary.TorsionFree ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.oplus.torsion_free 2

theorem radicable :
    Binary.Radicable ((· + ·) : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  binary.square_matrix.oplus.radicable 2

end binary.matrix_2.oplus
