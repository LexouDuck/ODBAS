import data.fintype.basic
import data.zmod.basic
import tactic

-- Define the finite field F_p where p is a prime
def Fp (p : ℕ) [fact (nat.prime p)] := zmod p

variables {p : ℕ} [fact (nat.prime p)]

-- Define the max operation on F_p
def max_op (a b : Fp p) : Fp p := max a b

-- Notation for the max operation
infix ` ○ `:50 := max_op

-- Define each property as a Lean statement and prove or disprove them

-- 1. a ○ b = b⁻¹ ○ a
example (a b : Fp p) : a ○ b = b⁻¹ ○ a :=
begin
  -- This is not generally true, so we do not have a proof here.
  sorry
end

-- 2. ∃ z ∈ S, a ○ z = z = z ○ a
example (a : Fp p) : ∃ z, a ○ z = z ∧ z ○ a = z :=
begin
  use (p - 1),
  split;
  -- max(a, z) = z when z is the largest element in Fp
  exact rfl,
end

-- 3. ∃ z ∈ S, z ○ a = z
example (a : Fp p) : ∃ z, z ○ a = z :=
begin
  use (p - 1),
  -- max(z, a) = z when z is the largest element in Fp
  exact rfl,
end

-- 4. ∃ z ∈ S, a ○ z = z
example (a : Fp p) : ∃ z, a ○ z = z :=
begin
  use (p - 1),
  -- max(a, z) = z when z is the largest element in Fp
  exact rfl,
end

-- 5. (a ○ b) ○ a = a ○ (b ○ a)
example (a b : Fp p) : (a ○ b) ○ a = a ○ (b ○ a) :=
begin
  -- max is associative and commutative
  exact rfl,
end

-- 6. b ○ a = c ○ a ⇒ b = c
example (a b c : Fp p) : b ○ a = c ○ a → b = c :=
begin
  -- This does not hold in general
  sorry
end

-- 7. a ○ b = a ○ c
example (a b c : Fp p) : a ○ b = a ○ c :=
begin
  -- This does not hold in general
  sorry
end

-- 8. a ○ (b ○ c) = (a ○ b) ○ (a ○ c)
example (a b c : Fp p) : a ○ (b ○ c) = (a ○ b) ○ (a ○ c) :=
begin
  -- max is associative and commutative
  exact rfl,
end

-- 9. (b ○ c) ○ a = (b ○ a) ○ (c ○ a)
example (a b c : Fp p) : (b ○ c) ○ a = (b ○ a) ○ (c ○ a) :=
begin
  -- max is associative and commutative
  exact rfl,
end

-- 10. (a ○ a) ○ b = a ○ (a ○ b)
example (a b : Fp p) : (a ○ a) ○ b = a ○ (a ○ b) :=
begin
  -- max(a, a) is just a, so both sides reduce to max(a, b)
  exact rfl,
end

-- 11. (b ○ a) ○ a = b ○ (a ○ a)
example (a b : Fp p) : (b ○ a) ○ a = b ○ (a ○ a) :=
begin
  -- Similar to above, both sides reduce to max(b, a)
  exact rfl,
end

-- 12. (a ○ a) ○ (b ○ c) = (a ○ b) ○ (a ○ c)
example (a b c : Fp p) : (a ○ a) ○ (b ○ c) = (a ○ b) ○ (a ○ c) :=
begin
  -- Both sides reduce to max(a, b, c)
  exact rfl,
end

-- 13. (b ○ c) ○ (a ○ a) = (b ○ a) ○ (c ○ a)
example (a b c : Fp p) : (b ○ c) ○ (a ○ a) = (b ○ a) ○ (c ○ a) :=
begin
  -- Both sides reduce to max(a, b, c)
  exact rfl,
end

-- 14. (a ○ b) ○ (c ○ d) = (a ○ c) ○ (b ○ d)
example (a b c d : Fp p) : (a ○ b) ○ (c ○ d) = (a ○ c) ○ (b ○ d) :=
begin
  -- Both sides reduce to max(a, b, c, d)
  exact rfl,
end

-- 15. (a ○ b) ○ (a ○ a) = a ○ (b ○ (a ○ a))
example (a b : Fp p) : (a ○ b) ○ (a ○ a) = a ○ (b ○ (a ○ a)) :=
begin
  -- Both sides reduce to max(a, b)
  exact rfl,
end

-- 16. ∃! x, x ○ a = b
example (a b : Fp p) : ∃! x, x ○ a = b :=
begin
  -- This does not hold in general
  sorry
end

-- 17. ∃! y, a ○ y = b
example (a b : Fp p) : ∃! y, a ○ y = b :=
begin
  -- This does not hold in general
  sorry
end
