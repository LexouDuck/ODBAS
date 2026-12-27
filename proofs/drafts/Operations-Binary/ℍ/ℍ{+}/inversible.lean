import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Defs


structure Quaternion (R : Type*) [CommRing R] where
  a : R
  b : R
  c : R
  d : R


variables {R : Type*} [CommRing R]

-- Define the addition of quaternions
instance : Add (Quaternion R) :=
  ⟨λ q1 q2, ⟨q1.a + q2.a, q1.b + q2.b, q1.c + q2.c, q1.d + q2.d⟩⟩

-- Define the additive identity (zero quaternion)
instance : Zero (Quaternion R) :=
  ⟨⟨0, 0, 0, 0⟩⟩

-- Define the additive inverse of a quaternion
instance : Neg (Quaternion R) :=
  ⟨λ q, ⟨-q.a, -q.b, -q.c, -q.d⟩⟩

-- Define quaternion equality
@[ext] lemma ext {q1 q2 : Quaternion R} (h1 : q1.a = q2.a) (h2 : q1.b = q2.b) (h3 : q1.c = q2.c) (h4 : q1.d = q2.d) : q1 = q2 :=
by { cases q1, cases q2, congr; assumption }

-- Prove that every quaternion has an additive inverse
theorem add_left_neg (q : Quaternion R) : -q + q = (0 : Quaternion R) :=
begin
  -- Expand out the definitions
  ext; 
  simp,
end

end Quaternion
