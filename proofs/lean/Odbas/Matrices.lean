import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul

namespace Odbas.Matrices

/-- The product of the entries at the same place. -/
abbrev hadamard {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => A i j * B i j

end Odbas.Matrices
