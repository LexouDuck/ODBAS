import data.zmod.basic
import order.basic -- For max operation
def p : ℕ := 5
def F_p := zmod p

example (a b : F_p) : max (max a b) a = max a (max b a) :=
begin
  -- Since max(a, b) = max(b, a), and max(max(a, b), a) = max(a, max(b, a))
  exact max_assoc a b a,
end
