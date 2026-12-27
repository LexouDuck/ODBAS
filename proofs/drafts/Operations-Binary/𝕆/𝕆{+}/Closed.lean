-- Define what it means to be a positive odd number
def isPositiveOdd (n : ℕ) : Prop :=
  n > 0 ∧ n % 2 = 1

-- Prove that the sum of two positive odd numbers is even
lemma sum_of_two_positive_odds_is_even (a b : ℕ) 
  (ha : isPositiveOdd a) (hb : isPositiveOdd b) : 
  (a + b) % 2 = 0 :=
begin
  cases ha with ha1 ha2,
  cases hb with hb1 hb2,
  -- Use the fact that odd numbers modulo 2 are 1
  have h : (a % 2 + b % 2) % 2 = 0 :=
    by simp [ha2, hb2, nat.add_mod, nat.mod_eq_of_lt (nat.zero_lt_succ _)],
  exact h,
end

-- Prove that the product of two positive odd numbers is also odd
lemma product_of_two_positive_odds_is_odd (a b : ℕ) 
  (ha : isPositiveOdd a) (hb : isPositiveOdd b) : 
  isPositiveOdd (a * b) :=
begin
  cases ha with ha1 ha2,
  cases hb with hb1 hb2,
  -- Product of two odd numbers is odd
  split,
  { exact mul_pos ha1 hb1 },
  { exact nat.mod_mul a b 1 }
end
