import data.zmod.basic
import algebra.group.power

-- Define a finite field F_p^k
def p : ℕ := 3
def k : ℕ := 2
def F_p_k := zmod (p ^ k)

-- Example function to check the order of an element
def order_of_element (a : F_p_k) : ℕ :=
  nat.find (λ d, a ^ d = 1)

-- Example to show that there exists an integer n such that a^n = 1
example (a : F_p_k) (a_ne_0 : a ≠ 0) : ∃ n : ℕ, a ^ n = 1 :=
begin
  use order_of_element a,
  exact (nat.find_spec (λ d, a ^ d = 1) (nat.find_mem (λ d, a ^ d = 1))),
end
