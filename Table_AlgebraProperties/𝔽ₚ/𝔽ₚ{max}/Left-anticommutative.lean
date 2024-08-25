import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Basic -- For max operation

def p : ℕ := 5
def F_p := ZMod p

example (a b : F_p) : max (max a b) a = max a (max b a) :=
begin
  -- Use the associative property of the max function
  exact max_assoc a b a,
end
