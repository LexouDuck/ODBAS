import data.zmod.basic

-- Define n as a natural number
variables (n : ℕ)

-- Consider a and b in F_n (integers modulo n)
def F_n := fin n

-- Let's define a, b as elements in F_n
variables (a b : F_n)

-- Compute a mod a, which should be 0
example : a % a = 0 :=
begin
  rw mod_self,
end

-- Trying to define b mod 0 would be undefined
example : b % (a % a) = b % 0 := 
begin
  rw mod_self a,
  -- However, b % 0 is undefined
  -- No meaningful value can be assigned here, and it leads to an error
end
