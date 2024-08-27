import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic

-- Define the modulo addition operation
def mod_add (n : ℕ) (a b : ℕ) : ℕ :=
  (a + b) % n

-- Prove commutativity of modulo addition
lemma mod_add_comm (n a b : ℕ) : mod_add n a b = mod_add n b a :=
begin
  -- Unfold the definition of mod_add
  unfold mod_add,
  -- Use the commutativity of addition
  exact Nat.add_comm _ _,
end

-- Define the modulo multiplication operation
def mod_mul (n : ℕ) (a b : ℕ) : ℕ :=
  (a * b) % n

-- Prove commutativity of modulo multiplication
lemma mod_mul_comm (n a b : ℕ) : mod_mul n a b = mod_mul n b a :=
begin
  -- Unfold the definition of mod_mul
  unfold mod_mul,
  -- Use the commutativity of multiplication
  exact Nat.mul_comm _ _,
end
