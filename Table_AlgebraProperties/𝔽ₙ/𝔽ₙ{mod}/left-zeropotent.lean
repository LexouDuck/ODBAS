import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Mod

-- Define n as a natural number
variables (n : ℕ)

-- Consider a and b in F_n (integers modulo n)
def F_n := Fin n

-- Let's define a, b as elements in F_n
variables (a b : F_n)

-- Compute a mod a, which should be 0
example : (a : ℕ) % (a : ℕ) = 0 :=
begin
  rw Nat.mod_self,
end

-- Trying to define b mod 0 would be undefined
example : (b : ℕ) % ((a : ℕ) % (a : ℕ)) = (b : ℕ) % 0 := 
begin
  rw Nat.mod_self,
  -- However, b % 0 is undefined
  -- No meaningful value can be assigned here, and it leads to an error
  exact absurd rfl (Nat.not_dvd_zero _),
end
