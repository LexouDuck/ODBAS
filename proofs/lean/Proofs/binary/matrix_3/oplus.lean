import Odbas
import Proofs.binary.square_matrix.oplus

/-! (ℝ^{3×3}, ⊕) -/

namespace binary.matrix_3.oplus
open Odbas

theorem closed :
    Binary.Closed ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.oplus.closed 3

theorem unital :
    Binary.Unital ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.oplus.unital 3

theorem inversible :
    Binary.Inversible ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.oplus.inversible 3

theorem left_cancellative :
    Binary.LeftCancellative ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.oplus.left_cancellative 3

theorem associative :
    Binary.Associative ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.oplus.associative 3

theorem commutative :
    Binary.Commutative ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.oplus.commutative 3

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.oplus.left_absorbant 3

theorem idempotent :
    ¬ Binary.Idempotent ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.oplus.idempotent 3

theorem unipotent :
    ¬ Binary.Unipotent ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.oplus.unipotent 3

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.oplus.left_zeropotent 3

theorem well_defined :
    Binary.WellDefined ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.oplus.well_defined 3

theorem left_unar :
    ¬ Binary.LeftUnar ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.oplus.left_unar 3

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.oplus.left_autodistributive 3

theorem periodic :
    ¬ Binary.Periodic ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.oplus.periodic 3

theorem torsion_free :
    Binary.TorsionFree ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.oplus.torsion_free 3

theorem radicable :
    Binary.Radicable ((· + ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.oplus.radicable 3

end binary.matrix_3.oplus
