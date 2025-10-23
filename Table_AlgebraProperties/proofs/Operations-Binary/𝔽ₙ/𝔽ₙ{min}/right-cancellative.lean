import Mathlib.Data.Fin.Basic

-- Define a custom type for finite set `n`, where `n` is non-prime
def F (n : ℕ) : Type := Fin n

-- Define the `min` operation on F n
def min_op {n : ℕ} (a b : F n) : F n :=
  if a.val ≤ b.val then a else b

-- Define the implication to prove that b ∘ a = c ∘ a does not imply b = c
lemma min_op_not_injective {n : ℕ} (h : 1 < n) :
  ∃ (a b c : F n), min_op a b = min_op a c ∧ b ≠ c :=
begin
  -- Consider the specific case of `n = 4`, a small non-prime number
  let a : F 4 := ⟨1, Nat.lt_succ_self 3⟩,  -- a = 1 in F_4
  let b : F 4 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩, -- b = 2 in F_4
  let c : F 4 := ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))⟩, -- c = 3 in F_4

  use [a, b, c], -- Set up our specific values

  split,

  -- Show min_op a b = min_op a c
  { simp [min_op], 
    -- min_op a b = min_op a c because min_op a b = a and min_op a c = a
    split_ifs; refl, },

  -- Show b ≠ c
  { intro hbc,
    -- Contradiction because 2 ≠ 3 in F_4
    have : b.val ≠ c.val := by norm_num,
    rw Fin.ext_iff at hbc,
    contradiction,
  },
end
