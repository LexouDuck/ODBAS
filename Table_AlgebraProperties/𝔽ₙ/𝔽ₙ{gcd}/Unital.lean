import data.gcd.basic -- Import the gcd module

-- natural number and F_n as a finite ring
variables (n : ℕ) (a e : ℕ)

-- Consider a, e in F_n, meaning modulo n
def F_n := fin n

-- Prove that the gcd identity element must be a itself
example (a : ℕ) : ∃! e : ℕ, gcd a e = a :=
begin
  -- Use the fact that the only element e satisfying gcd(a, e) = a is e = a
  use a,
  split,
  { exact nat.gcd_self a, },
  { intros y hy,
    have h1 := nat.gcd_dvd_left a y,
    have h2 := nat.gcd_dvd_right a y,
    rw hy at h1,
    rw hy at h2,
    exact nat.eq_of_dvd_of_dvd h1 h2,
  }
end
