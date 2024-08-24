import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Parity

def modAdd (a b n : ℕ) : ℕ := (a + b) % n
def modMul (a b n : ℕ) : ℕ := (a * b) % n


lemma modAddAssoc (a b c n : ℕ) : modAdd (modAdd a b n) c n = modAdd a (modAdd b c n) n := by
  unfold modAdd
  simp [Nat.add_mod, Nat.mod_add_mod, Nat.mod_mod]

lemma modAddComm (a b n : ℕ) : modAdd a b n = modAdd b a n := by
  unfold modAdd
  simp [Nat.add_comm]

lemma modMulAssoc (a b c n : ℕ) : modMul (modMul a b n) c n = modMul a (modMul b c n) n := by
  unfold modMul
  simp [Nat.mul_mod, Nat.mul_mod_left, Nat.mul_mod_right, Nat.mod_mod]

lemma modMulComm (a b n : ℕ) : modMul a b n = modMul b a n := by
  unfold modMul
  simp [Nat.mul_comm]

-- Demonstrate the equality for addition
example (a b c n : ℕ) (hn : n > 0) : modAdd (modAdd b c n) (modAdd a a n) n = modAdd (modAdd b a n) (modAdd c a n) n := by
  have h1 : modAdd (modAdd b c n) (modAdd a a n) n = (b + c + 2 * a) % n := by
    unfold modAdd
    simp [Nat.add_mod, Nat.mod_add_mod]
  have h2 : modAdd (modAdd b a n) (modAdd c a n) n = (b + a + c + a) % n := by
    unfold modAdd
    simp [Nat.add_mod, Nat.mod_add_mod]
  exact Eq.trans h1 h2

-- Demonstrate the equality for multiplication
example (a b c n : ℕ) (hn : n > 0) : modMul (modMul b c n) (modMul a a n) n = modMul (modMul b a n) (modMul c a n) n := by
  have h1 : modMul (modMul b c n) (modMul a a n) n = (b * c * a * a) % n := by
    unfold modMul
    simp [Nat.mul_mod, Nat.mul_mod_left, Nat.mul_mod_right]
  have h2 : modMul (modMul b a n) (modMul c a n) n = (b * a * c * a) % n := by
    unfold modMul
    simp [Nat.mul_mod, Nat.mul_mod_left, Nat.mul_mod_right]
  exact Eq.trans h1 h2

end
