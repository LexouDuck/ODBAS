import Mathlib.Data.Nat.Gcd -- Import the gcd module

-- natural number and F_n as a finite ring
variable (n : ℕ)

-- Consider a, e in F_n, meaning modulo n
def F_n := Fin n

-- Prove that the gcd identity element must be a itself
example (a : ℕ) : ∃! e : ℕ, Nat.gcd a e = a :=
begin
  -- Use the fact that the only element e satisfying gcd(a, e) = a is e = a
  use a,
  split,
  { exact Nat.gcd_self a },
  { intros y hy,
    have h1 := Nat.gcd_dvd_left a y,
    have h2 := Nat.gcd_dvd_right a y,
    rw hy at h1,
    rw hy at h2,
    exact Nat.eq_of_dvd_of_dvd h1 h2 }
end
