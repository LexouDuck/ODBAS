import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Modeq
import Mathlib.Tactic

example : ¬ ∀ (a b n : ℕ) (hb : Nat.gcd b n = 1), a % b = (Nat.mulInvMod b n hb) % a :=
begin
  -- Assume n = 7, a = 3, b = 2
  let n := 7,
  let a := 3,
  let b := 2,

  -- Assume gcd(b, n) = 1, which implies the multiplicative inverse of b mod n exists
  have hb : Nat.gcd b n = 1 := Nat.gcd_rec b n,

  -- Calculate a % b and b's inverse mod n
  let lhs := a % b, -- This is 3 % 2, which is 1
  let rhs := (Nat.mulInvMod b n hb) % a, -- This should be (inverse of 2 mod 7) % 3

  -- Explicitly compute the multiplicative inverse of 2 mod 7
  let b_inv := Nat.mulInvMod b n hb, -- This gives 4, because 2 * 4 ≡ 1 (mod 7)

  -- Explicitly compute the modulo operation on the right-hand side
  let rhs := b_inv % a, -- This gives 4 % 3, which is 1

  -- Compare the lhs and rhs
  have h : lhs = rhs := by rfl, -- LHS and RHS both are 1 in this particular example

  -- Try a different example with a = 3, b = 5, n = 7
  let a := 3,
  let b := 5,
  let n := 7,

  -- Check gcd of b and n
  have hb : Nat.gcd b n = 1 := Nat.gcd_rec b n,

  -- Calculate a % b and b's inverse mod n
  let lhs := a % b, -- This is 3 % 5, which is 3
  let rhs := (Nat.mulInvMod b n hb) % a, -- This should be (inverse of 5 mod 7) % 3

  -- Explicitly compute the multiplicative inverse of 5 mod 7
  let b_inv := Nat.mulInvMod b n hb, -- This gives 3, because 5 * 3 ≡ 1 (mod 7)

  let rhs := b_inv % a, -- This gives 3 % 3, which is 0

  -- Show that lhs and rhs are not equal
  have hne : lhs ≠ rhs := by norm_num,


  exact hne,
end
