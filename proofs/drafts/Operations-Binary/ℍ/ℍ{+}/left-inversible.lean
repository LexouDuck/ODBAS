import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic

-- Define the quaternion type using a record with four real components
structure Quaternion where
  re : ℝ -- real part
  i : ℝ -- imaginary part i
  j : ℝ -- imaginary part j
  k : ℝ -- imaginary part k

namespace Quaternion

-- Define addition of quaternions
instance : Add Quaternion :=
  ⟨λ a b, 
    { re := a.re + b.re,
      i := a.i + b.i,
      j := a.j + b.j,
      k := a.k + b.k }⟩

-- Define the zero quaternion
instance : Zero Quaternion :=
  ⟨{ re := 0, i := 0, j := 0, k := 0 }⟩

-- Define the negation of a quaternion
instance : Neg Quaternion :=
  ⟨λ a, 
    { re := -a.re,
      i := -a.i,
      j := -a.j,
      k := -a.k }⟩

-- Prove that every quaternion has an additive inverse
lemma add_left_neg (a : Quaternion) : -a + a = 0 :=
begin
  -- Expand the definitions of addition and negation
  cases a,
  simp [Add.add, Neg.neg, Zero.zero],
  -- Show each component equals zero
  split; ring,
end

end Quaternion
