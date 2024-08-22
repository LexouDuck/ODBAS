import data.finset
import data.zmod.basic

import data.zmod.basic


lemma add_condition_not_satisfied {p : ℕ} (hp : p.prime) (a b : zmod p) :
  a + b ≠ b - a :=
begin
  -- Assume a + b = b - a and derive a contradiction
  assume h : a + b = b - a,

  have h1 : a + a + b = b - a + a, from by { rw h, simp [add_assoc, add_left_inj] },

  -- Simplify the right-hand side
  simp only [sub_add_eq_sub_sub] at h1,

  -- We get a contradiction if a is not zero
  have h2 : 2 * a = 0, from by { simp [sub_eq_iff_eq_add] at h1; exact h1 },

  -- In Z/pZ, if p is prime, then 2a = 0 implies a = 0
  -- This can be proved because 2 ≠ 0 in Z/pZ for p > 2
  exact (ne_of_lt (nat.prime.gt_one hp) h2).elim,
end
