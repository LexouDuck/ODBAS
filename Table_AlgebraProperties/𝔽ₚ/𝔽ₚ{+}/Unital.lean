import data.zmod.basic
import algebra.field

-- Define the finite field F_p (where p is a prime number)
example (p : ℕ) [fact p.prime] (a : zmod p) : ∃! e : zmod p, a + e = a :=
begin
  -- The unique element is 0
  use 0,
  split,
  { -- Prove that 0 satisfies the condition
    exact add_zero a,
  },
  { -- Prove that 0 is the unique element that satisfies the condition
    intros y hy,
    calc
      y = y + 0 : by rw add_zero y
      ... = 0 : by rw ←hy; exact add_zero a
  }
end
